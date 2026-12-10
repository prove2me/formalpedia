-- Prove2me | solution 1 for GaussMixGated.ExactReal.corollary_3_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-10T13:28:07.175125+00:00
-- url     : https://prove2.me/submissions/a80c9416-b313-440f-880c-9f12182aba38
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet
import Theorems.hex_27.hex_4f.Thm_GaussMixGated_ExactReal_lemma_3_2

/-!
# Corollary 3.3 (The actual accepted moment): reduction to Lemma 3.2

Zheng–Xie–He, STOC 2027 #36, Corollary 3.3 (PDF p. 11). The source proof observes that the prior
history may depend on the new gate but still `a₁(u) ≤ α(u)`, and then combines conditional
independence with (17), i.e. part 2 of Lemma 3.2.

* **Equality.** Under `viewHistoryLaw` the atom index, the gate-side noise `G_A`, the query-side
  noise `G_B`, the history randomness `R₀` and the sketches are independent. Tonelli on the product
  law splits the integral atom by atom; for a fixed atom `u_i` the event `H₁` depends only on
  `(G_A, R₀, sketches)` and the integrand `‖F(B)‖²` only on `G_B`, so the integral factors as
  `M(u_i) · a₁(u_i)` (`inner_lintegral`). The query-side integral is `M(u_i)` because a polynomial
  of a Gaussian vector is integrable (`integrable_sqNorm_eval`).
* **Inequality.** Dropping the history only enlarges the accepted event, and the history
  coordinate integrates out, so `a₁(u) ≤ α(u)` (`appendedAcceptance_le_gateAcceptance`). Lemma 3.2
  gives `α(u) M(u) ≤ √K_q T`; average over the atoms with `∑ w_i = 1`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GaussMixGated.ExactReal.Cor33Proof

open GaussMixGated.ExactReal

/-! ### The noise laws are probability measures -/

instance isProbabilityMeasure_gaussVec (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance isProbabilityMeasure_sketchNoise (n q : ℕ) : IsProbabilityMeasure (sketchNoise n q) := by
  unfold sketchNoise; infer_instance

instance isProbabilityMeasure_gateNoise (n q : ℕ) : IsProbabilityMeasure (gateNoise n q) := by
  unfold gateNoise; infer_instance

/-! ### Continuity of the sketches and measurability of the gate -/

open scoped ContDiff in
/-- Polynomial evaluation is smooth. -/
lemma contDiff_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin n → ℝ => a))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

open scoped ContDiff in
/-- `D^h F_j(x)[y]` is jointly continuous in `(x, y)`. -/
lemma continuous_derivApply {n r : ℕ} (F : PolyMap n r) (h : ℕ) (j : Fin r) :
    Continuous (fun p : (Fin n → ℝ) × (Fin h → Fin n → ℝ) => derivApply F h p.1 j p.2) := by
  have hc : Continuous (iteratedFDeriv ℝ h (fun z : Fin n → ℝ => MvPolynomial.eval z (F j))) :=
    (contDiff_eval (F j)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  exact (hc.comp continuous_fst).eval continuous_snd

/-- The sketch (16) is jointly continuous in its noise and its input. -/
lemma continuous_sketch {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) :
    Continuous (fun p : SketchNoise n q × (Fin n → ℝ) => sketch F q v p.1.1 p.1.2 p.2) := by
  refine continuous_pi fun j => ?_
  simp only [sketch]
  refine continuous_finsetSum _ fun h _ => ?_
  refine (continuous_const.mul ?_).mul ?_
  · exact (continuous_derivApply F h j).comp
      (continuous_snd.prodMk (continuous_pi fun l => (continuous_apply _).comp
        (continuous_fst.comp continuous_fst)))
  · exact continuous_finsetProd _ fun l _ => (continuous_apply l).comp
      (continuous_snd.comp continuous_fst)

lemma continuous_sqNorm {r : ℕ} : Continuous (fun y : Fin r → ℝ => sqNorm y) := by
  unfold sqNorm; fun_prop

lemma continuous_sqNorm_eval {n r : ℕ} (F : PolyMap n r) :
    Continuous (fun x : Fin n → ℝ => sqNorm (F.eval x)) := by
  unfold sqNorm PolyMap.eval
  exact continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval (p := F j)).pow 2

lemma sqNorm_nonneg {r : ℕ} (y : Fin r → ℝ) : 0 ≤ sqNorm y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The acceptance event of the gate is measurable in (sketches, gate input). -/
lemma measurableSet_gate {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v T : ℝ) :
    MeasurableSet {p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) | GateAccepts F q v T p.1 p.2} := by
  have hset : {p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) | GateAccepts F q v T p.1 p.2} =
      ⋂ k : Fin 8, {p | sqNorm (sketch F q v (p.1 k).1 (p.1 k).2 p.2) ≤ T} := by
    ext p; simp [GateAccepts]
  rw [hset]
  refine MeasurableSet.iInter fun k => ?_
  have hin : Continuous (fun p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) => (p.1 k, p.2)) :=
    ((continuous_apply k).comp continuous_fst).prodMk continuous_snd
  have hc : Continuous (fun p : (Fin 8 → SketchNoise n q) × (Fin n → ℝ) =>
      sqNorm (sketch F q v (p.1 k).1 (p.1 k).2 p.2)) :=
    continuous_sqNorm.comp ((continuous_sketch F q v).comp hin)
  exact measurableSet_le hc.measurable measurable_const

/-- The gate event along measurable maps `ρ` (sketches) and `x` (gate input) is measurable. -/
lemma measurableSet_gateAccepts {α : Type*} [MeasurableSpace α] {n r q : ℕ} (F : PolyMap n r)
    (v T : ℝ) {ρ : α → (Fin 8 → SketchNoise n q)} {x : α → (Fin n → ℝ)}
    (hρ : Measurable ρ) (hx : Measurable x) :
    MeasurableSet {a | GateAccepts F q v T (ρ a) (x a)} := by
  have h := (measurableSet_gate F q v T).preimage (hρ.prodMk hx)
  simpa only [Set.preimage, Set.mem_ofPred_eq] using h

/-- The prior-history event along measurable maps is measurable. -/
lemma measurableSet_history {α : Type*} [MeasurableSpace α] {n : ℕ} {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (H₀ : (Fin n → ℝ) → Ω₀ → Prop)
    (hH₀ : MeasurableSet {p : (Fin n → ℝ) × Ω₀ | H₀ p.1 p.2}) {x : α → (Fin n → ℝ)}
    {R : α → Ω₀} (hx : Measurable x) (hR : Measurable R) :
    MeasurableSet {a | H₀ (x a) (R a)} := by
  have h := hH₀.preimage (hx.prodMk hR)
  simpa only [Set.preimage, Set.mem_ofPred_eq] using h

/-! ### Polynomials of a Gaussian vector are integrable -/

lemma integrable_affine_pow (a c : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => (a + c * x) ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hL : MemLp (fun x : ℝ => a + c * x) k (gaussianReal 0 1) := by
    have h2 : MemLp (fun x : ℝ => c * x) k (gaussianReal 0 1) := by
      simpa using (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0∞)
        (ENNReal.natCast_ne_top k)).const_mul c
    exact (memLp_const a).add h2
  refine (hL.integrable_norm_pow hk.ne').mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp [norm_pow]

lemma integrable_eval_affine {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (u : Fin n → ℝ) (c : ℝ) :
    Integrable (fun g : Fin n → ℝ => MvPolynomial.eval (u + c • g) p) (gaussVec n) := by
  have hmono : ∀ d : Fin n →₀ ℕ,
      Integrable (fun g : Fin n → ℝ => ∏ i, (u i + c * g i) ^ d i) (gaussVec n) := by
    intro d
    exact Integrable.fintype_prod (f := fun i (x : ℝ) => (u i + c * x) ^ d i)
      (fun i => integrable_affine_pow (u i) c (d i))
  have heq : (fun g : Fin n → ℝ => MvPolynomial.eval (u + c • g) p) =
      fun g => ∑ d ∈ p.support, p.coeff d * ∏ i, (u i + c * g i) ^ d i := by
    funext g
    rw [MvPolynomial.eval_eq']
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact integrable_finsetSum _ fun d _ => (hmono d).const_mul (p.coeff d)

lemma integrable_sqNorm_eval {n r : ℕ} (F : PolyMap n r) (u : Fin n → ℝ) (c : ℝ) :
    Integrable (fun g : Fin n → ℝ => sqNorm (F.eval (u + c • g))) (gaussVec n) := by
  unfold sqNorm PolyMap.eval
  refine integrable_finsetSum _ fun j _ => ?_
  refine (integrable_eval_affine (F j ^ 2) u c).congr (ae_of_all _ fun g => ?_)
  simp only [map_pow]

lemma momentM_nonneg {n r : ℕ} (F : PolyMap n r) (v : ℝ) (u : Fin n → ℝ) :
    0 ≤ momentM F v u :=
  integral_nonneg fun _ => sqNorm_nonneg _

lemma lintegral_eq_momentM {n r : ℕ} (F : PolyMap n r) (v : ℝ) (u : Fin n → ℝ) :
    ∫⁻ g, ENNReal.ofReal (sqNorm (F.eval (u + Real.sqrt v • g))) ∂gaussVec n =
      ENNReal.ofReal (momentM F v u) := by
  rw [momentM, ofReal_integral_eq_lintegral_ofReal (integrable_sqNorm_eval F u _)
    (ae_of_all _ fun g => sqNorm_nonneg _)]

/-! ### The appended acceptance is at most the gate acceptance: `a₁(u) ≤ α(u)` -/

lemma appendedAcceptance_nonneg {n r q : ℕ} (F : PolyMap n r) (v T : ℝ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) (H₀ : (Fin n → ℝ) → Ω₀ → Prop) (a : Fin n → ℝ) :
    0 ≤ appendedAcceptance F q v T lam₀ H₀ a :=
  measureReal_nonneg

lemma appendedAcceptance_le_gateAcceptance {n r q : ℕ} (F : PolyMap n r) (v T : ℝ) {Ω₀ : Type*}
    [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀]
    (H₀ : (Fin n → ℝ) → Ω₀ → Prop) (a : Fin n → ℝ) :
    appendedAcceptance F q v T lam₀ H₀ a ≤ gateAcceptance F q v T a := by
  have hA1 : Measurable (fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) =>
      a + Real.sqrt v • p.1) := by fun_prop
  have hA2 : Measurable (fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) =>
      a + Real.sqrt v • p.1) := by fun_prop
  have hG1 : MeasurableSet {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
      GateAccepts F q v T p.2 (a + Real.sqrt v • p.1)} :=
    measurableSet_gateAccepts F v T
      (ρ := fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) => p.2)
      (x := fun p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) => a + Real.sqrt v • p.1)
      measurable_snd hA1
  have hG2 : MeasurableSet {p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
      GateAccepts F q v T p.2.2 (a + Real.sqrt v • p.1)} :=
    measurableSet_gateAccepts F v T
      (ρ := fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) => p.2.2)
      (x := fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) => a + Real.sqrt v • p.1)
      measurable_snd.snd hA2
  -- dropping the prior history enlarges the accepted event
  have h1 : appendedAcceptance F q v T lam₀ H₀ a ≤
      ((gaussVec n).prod (lam₀.prod (gateNoise n q))).real
        {p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
          GateAccepts F q v T p.2.2 (a + Real.sqrt v • p.1)} := by
    unfold appendedAcceptance
    exact measureReal_mono fun p hp => hp.2
  -- the history coordinate integrates out (`lam₀` is a probability measure)
  have h2 : ((gaussVec n).prod (lam₀.prod (gateNoise n q)))
        {p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
          GateAccepts F q v T p.2.2 (a + Real.sqrt v • p.1)} =
      ((gaussVec n).prod (gateNoise n q))
        {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
          GateAccepts F q v T p.2 (a + Real.sqrt v • p.1)} := by
    rw [Measure.prod_apply hG2, Measure.prod_apply hG1]
    refine lintegral_congr fun g => ?_
    have hslice : (Prod.mk g ⁻¹' {p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
        GateAccepts F q v T p.2.2 (a + Real.sqrt v • p.1)}) =
        (Set.univ : Set Ω₀) ×ˢ (Prod.mk g ⁻¹' {p : (Fin n → ℝ) × (Fin 8 → SketchNoise n q) |
          GateAccepts F q v T p.2 (a + Real.sqrt v • p.1)}) := by
      ext ⟨R, ρ⟩; simp
    rw [hslice, Measure.prod_prod, measure_univ, one_mul]
  calc appendedAcceptance F q v T lam₀ H₀ a ≤ _ := h1
    _ = gateAcceptance F q v T a := by
      rw [gateAcceptance, measureReal_def, measureReal_def, h2]

/-! ### Conditional independence: the integral for one latent atom -/

lemma inner_lintegral {n r q : ℕ} (F : PolyMap n r) (v T : ℝ) {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (lam₀ : Measure Ω₀) [IsProbabilityMeasure lam₀] (H₀ : (Fin n → ℝ) → Ω₀ → Prop)
    (hH₀ : MeasurableSet {p : (Fin n → ℝ) × Ω₀ | H₀ p.1 p.2}) (a : Fin n → ℝ) :
    ∫⁻ y, {y : (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
          H₀ (a + Real.sqrt v • y.1) y.2.2.1 ∧
            GateAccepts F q v T y.2.2.2 (a + Real.sqrt v • y.1)}.indicator
        (fun y => ENNReal.ofReal (sqNorm (F.eval (a + Real.sqrt v • y.2.1)))) y
        ∂((gaussVec n).prod ((gaussVec n).prod (lam₀.prod (gateNoise n q)))) =
      ENNReal.ofReal (momentM F v a) * ENNReal.ofReal (appendedAcceptance F q v T lam₀ H₀ a) := by
  have hA : Measurable (fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) =>
      a + Real.sqrt v • p.1) := by fun_prop
  have hSa : MeasurableSet {p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
      H₀ (a + Real.sqrt v • p.1) p.2.1 ∧ GateAccepts F q v T p.2.2 (a + Real.sqrt v • p.1)} := by
    rw [Set.ofPred_and]
    exact (measurableSet_history H₀ hH₀
        (x := fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) => a + Real.sqrt v • p.1)
        (R := fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) => p.2.1)
        hA measurable_snd.fst).inter
      (measurableSet_gateAccepts F v T
        (ρ := fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) => p.2.2)
        (x := fun p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) => a + Real.sqrt v • p.1)
        measurable_snd.snd hA)
  set Sa := {p : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
      H₀ (a + Real.sqrt v • p.1) p.2.1 ∧ GateAccepts F q v T p.2.2 (a + Real.sqrt v • p.1)}
    with hSa_def
  set f : (Fin n → ℝ) → ℝ≥0∞ := fun g => ENNReal.ofReal (sqNorm (F.eval (a + Real.sqrt v • g)))
    with hf_def
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((continuous_sqNorm_eval F).measurable.comp (by fun_prop))
  -- the integrand factors through `(G_A, R₀, sketches)` and `G_B`
  have hpt : ∀ y : (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q),
      {y : (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
          H₀ (a + Real.sqrt v • y.1) y.2.2.1 ∧
            GateAccepts F q v T y.2.2.2 (a + Real.sqrt v • y.1)}.indicator
        (fun y => ENNReal.ofReal (sqNorm (F.eval (a + Real.sqrt v • y.2.1)))) y =
      f y.2.1 * Sa.indicator (1 : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) → ℝ≥0∞) (y.1, y.2.2) := by
    rintro ⟨gA, gB, R, ρ⟩
    by_cases h : H₀ (a + Real.sqrt v • gA) R ∧ GateAccepts F q v T ρ (a + Real.sqrt v • gA)
    · simp [Set.indicator, h, Sa, f]
    · simp [Set.indicator, h, Sa, f]
  have hind : ∀ g, Measurable (fun z : Ω₀ × (Fin 8 → SketchNoise n q) => Sa.indicator (1 : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) → ℝ≥0∞) (g, z)) :=
    fun g => (measurable_one.indicator hSa).comp measurable_prodMk_left
  rw [lintegral_congr hpt, lintegral_prod _ ?meas]
  case meas =>
    exact ((hf.comp measurable_snd.fst).mul
      ((measurable_one.indicator hSa).comp (measurable_fst.prodMk measurable_snd.snd))).aemeasurable
  have hslice : ∀ g : Fin n → ℝ,
      ∫⁻ z, f z.1 * Sa.indicator (1 : (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) → ℝ≥0∞) (g, z.2) ∂((gaussVec n).prod (lam₀.prod (gateNoise n q))) =
        (∫⁻ x, f x ∂gaussVec n) * (lam₀.prod (gateNoise n q)) (Prod.mk g ⁻¹' Sa) := by
    intro g
    rw [lintegral_prod_mul hf.aemeasurable (hind g).aemeasurable]
    congr 1
    rw [← lintegral_indicator_one (measurable_prodMk_left hSa)]
    rfl
  rw [lintegral_congr hslice, lintegral_const_mul _ (measurable_measure_prodMk_left hSa),
    ← Measure.prod_apply hSa, hf_def, lintegral_eq_momentM, appendedAcceptance, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

end GaussMixGated.ExactReal.Cor33Proof

open GaussMixGated.ExactReal GaussMixGated.ExactReal.Cor33Proof

theorem solution {s n r : ℕ} (F : PolyMap n r) (q : ℕ) (hF : F.DegLE q) (v T : ℝ)
    (hv : 0 < v) (hT : 0 < T) (w : Fin s → ℝ) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (u : Fin s → Fin n → ℝ) {Ω₀ : Type*} [MeasurableSpace Ω₀] (lam₀ : Measure Ω₀)
    [IsProbabilityMeasure lam₀] (H₀ : (Fin n → ℝ) → Ω₀ → Prop)
    (hH₀ : MeasurableSet {p : (Fin n → ℝ) × Ω₀ | H₀ p.1 p.2}) :
    ∫⁻ ω, {ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) |
          H₀ (u ω.1 + Real.sqrt v • ω.2.1) ω.2.2.2.1 ∧
            GateAccepts F q v T ω.2.2.2.2 (u ω.1 + Real.sqrt v • ω.2.1)}.indicator
        (fun ω => ENNReal.ofReal (sqNorm (F.eval (u ω.1 + Real.sqrt v • ω.2.2.1)))) ω
        ∂viewHistoryLaw (n := n) (q := q) w lam₀ =
      ENNReal.ofReal
        (∑ i, w i * appendedAcceptance F q v T lam₀ H₀ (u i) * momentM F v (u i)) ∧
    ∑ i, w i * appendedAcceptance F q v T lam₀ H₀ (u i) * momentM F v (u i) ≤
      Real.sqrt (Kconst q) * T := by
  refine ⟨?_, ?_⟩
  · -- the equality: Tonelli over the atom index, then `inner_lintegral` for each atom
    rw [viewHistoryLaw, lintegral_prod _ ?meas]
    case meas =>
      refine (Measurable.indicator ?_ ?_).aemeasurable
      · have hu : Measurable (fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ ×
            (Fin 8 → SketchNoise n q) => u ω.1) := (measurable_of_finite u).comp measurable_fst
        have hB : Measurable (fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ ×
            (Fin 8 → SketchNoise n q) => u ω.1 + Real.sqrt v • ω.2.2.1) := by fun_prop
        exact ENNReal.measurable_ofReal.comp ((continuous_sqNorm_eval F).measurable.comp hB)
      · have hu : Measurable (fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ ×
            (Fin 8 → SketchNoise n q) => u ω.1) := (measurable_of_finite u).comp measurable_fst
        have hA : Measurable (fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ ×
            (Fin 8 → SketchNoise n q) => u ω.1 + Real.sqrt v • ω.2.1) := by fun_prop
        rw [Set.ofPred_and]
        exact (measurableSet_history H₀ hH₀
            (x := fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) =>
              u ω.1 + Real.sqrt v • ω.2.1)
            (R := fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) =>
              ω.2.2.2.1)
            hA measurable_snd.snd.snd.fst).inter
          (measurableSet_gateAccepts F v T
            (ρ := fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) =>
              ω.2.2.2.2)
            (x := fun ω : Fin s × (Fin n → ℝ) × (Fin n → ℝ) × Ω₀ × (Fin 8 → SketchNoise n q) =>
              u ω.1 + Real.sqrt v • ω.2.1)
            measurable_snd.snd.snd.snd hA)
    rw [atomLaw, lintegral_finsetSum_measure]
    simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin s)),
        0 ≤ w i * appendedAcceptance F q v T lam₀ H₀ (u i) * momentM F v (u i) := fun i _ =>
      mul_nonneg (mul_nonneg (hw i).le (appendedAcceptance_nonneg (q := q) F v T lam₀ H₀ (u i)))
        (momentM_nonneg F v (u i))
    rw [ENNReal.ofReal_sum_of_nonneg hnn]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (congrArg (ENNReal.ofReal (w i) * ·)
      (inner_lintegral (q := q) F v T lam₀ H₀ hH₀ (u i))).trans ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (hw i).le
        (appendedAcceptance_nonneg (q := q) F v T lam₀ H₀ (u i))),
      ENNReal.ofReal_mul (hw i).le]
    ring
  · -- the bound: `a₁ ≤ α` and Lemma 3.2 (17), averaged with `∑ wᵢ = 1`
    have hK : ∀ i, appendedAcceptance F q v T lam₀ H₀ (u i) * momentM F v (u i) ≤
        Real.sqrt (Kconst q) * T := by
      intro i
      have h32 := (GaussMixGated.ExactReal.lemma_3_2 F q hF v T hv hT (u i)).2.1
      exact (mul_le_mul_of_nonneg_right
        (appendedAcceptance_le_gateAcceptance (q := q) F v T lam₀ H₀ (u i))
        (momentM_nonneg F v (u i))).trans h32
    calc ∑ i, w i * appendedAcceptance F q v T lam₀ H₀ (u i) * momentM F v (u i)
        ≤ ∑ i, w i * (Real.sqrt (Kconst q) * T) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hK i) (hw i).le
      _ = Real.sqrt (Kconst q) * T := by rw [← Finset.sum_mul, hw1, one_mul]
