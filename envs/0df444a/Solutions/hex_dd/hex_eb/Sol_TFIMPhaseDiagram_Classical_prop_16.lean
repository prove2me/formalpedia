-- Prove2me | solution 1 for TFIMPhaseDiagram.Classical.prop_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:48:17.816186+00:00
-- url     : https://prove2.me/submissions/1ed9f8cc-ba90-44ac-b8e0-e9f0704089b3

import Definitions.hex_68.hex_8f.Def_TFIMPhaseDiagram_Classical_annealing
import Theorems.hex_3a.hex_36.Thm_TFIMPhaseDiagram_Classical_prop_33

-- ===== Solutions/P16A.lean =====

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.P16
open TFIMPhaseDiagram.Classical

section Tilt
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

lemma exp_int (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    Integrable (fun x => Real.exp (U x)) ν := by
  refine Integrable.of_bound (Real.measurable_exp.comp hU).aestronglyMeasurable (Real.exp B)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hB x))

lemma exp_int_pos (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    0 < ∫ x, Real.exp (U x) ∂ν := by
  have h := integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos (U x)).le) (exp_int ν U hU B hB)
  rw [h]
  have : Function.support (fun x => Real.exp (U x)) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [this]; simp

lemma tilt_lintegral (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (U x)) ∂ν = ENNReal.ofReal (∫ x, Real.exp (U x) ∂ν) :=
  (ofReal_integral_eq_lintegral_ofReal (exp_int ν U hU B hB)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm

lemma tilt_prob (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B) :
    IsProbabilityMeasure (tilt ν U) := by
  constructor
  unfold tilt
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    tilt_lintegral ν U hU B hB, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using exp_int_pos ν U hU B hB) ENNReal.ofReal_ne_top

lemma tilt_integral (U : A → ℝ) (hU : Measurable U) (B : ℝ) (hB : ∀ x, |U x| ≤ B)
    (f : A → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(tilt ν U) = (∫ x, f x * Real.exp (U x) ∂ν) / ∫ x, Real.exp (U x) ∂ν := by
  unfold tilt
  rw [integral_smul_measure, tilt_lintegral ν U hU B hB,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (exp_int_pos ν U hU B hB).le]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [div_eq_inv_mul]
  congr 1
  apply integral_congr_ae; filter_upwards with x; ring

end Tilt

section Stage
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
  (L : ℕ) (V : A → ℝ)

def Zf (lam : ℝ) : ℝ := ∫ x, Real.exp (lam * V x) ∂ν
def stageM (i : ℕ) : Measure A := tilt ν (fun x => ((i : ℝ) / (L : ℝ)) * V x)

variable {ν L V}

lemma bnd_scale (hV : ∀ x, |V x| ≤ (L : ℝ)) (c : ℝ) (hc : |c| ≤ 1) (x : A) : |c * V x| ≤ (L : ℝ) := by
  rw [abs_mul]; nlinarith [abs_nonneg (V x), abs_nonneg c, hV x]

lemma stage_prob (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (i : ℕ) (hi : i ≤ L) :
    IsProbabilityMeasure (stageM ν L V i) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  refine tilt_prob ν _ (measurable_const.mul hVm) L (fun x => bnd_scale hV _ ?_ x)
  rw [abs_of_nonneg (by positivity), div_le_one hL0]; exact_mod_cast hi

lemma stage_mean (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (i : ℕ) (hi : i ≤ L) :
    ∫ x, Real.exp (V x / L) ∂(stageM ν L V i) = Zf ν V ((i + 1 : ℕ) / (L : ℝ)) / Zf ν V ((i : ℕ) / (L : ℝ)) := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hc : |((i : ℝ) / (L : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hL0]; exact_mod_cast hi
  unfold stageM Zf
  rw [tilt_integral ν (fun x => ((i : ℝ) / (L : ℝ)) * V x) (measurable_const.mul hVm) L
    (fun x => bnd_scale hV _ hc x) (fun x => Real.exp (V x / L))
    (Real.measurable_exp.comp (hVm.div_const _)) (Real.exp 1) (fun x => by
      rw [abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.2
      rw [div_le_one hL0]; exact (le_abs_self _).trans (hV x))]
  congr 1
  apply integral_congr_ae; filter_upwards with x
  rw [← Real.exp_add]; congr 1; push_cast; field_simp; ring

lemma Zf_pos (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (c : ℝ) (hc : |c| ≤ 1) :
    0 < Zf ν V c :=
  exp_int_pos ν _ (measurable_const.mul hVm) L (fun x => bnd_scale hV c hc x)

lemma Zf_zero : Zf ν V 0 = 1 := by simp [Zf]

lemma telescope (f : ℕ → ℝ) (hf : ∀ i, f i ≠ 0) (n : ℕ) :
    ∏ i ∈ Finset.range n, f (i + 1) / f i = f n / f 0 := by
  induction n with
  | zero => simp [hf 0]
  | succ n ih => rw [Finset.prod_range_succ, ih]; field_simp [hf n]

lemma prod_stage_mean (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) :
    ∏ i : Fin L, ∫ x, Real.exp (V x / L) ∂(stageM ν L V i) = Zf ν V 1 := by
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  rw [Fin.prod_univ_eq_prod_range (fun i => ∫ x, Real.exp (V x / L) ∂(stageM ν L V i)) L]
  rw [Finset.prod_congr rfl (fun i hi => stage_mean hL hVm hV i (by rw [Finset.mem_range] at hi; omega))]
  set g : ℕ → ℝ := fun i => if i ≤ L then Zf ν V ((i : ℕ) / (L : ℝ)) else 1 with hg
  have hgne : ∀ i, g i ≠ 0 := by
    intro i; simp only [hg]; split_ifs with h
    · exact (Zf_pos hL hVm hV _ (by rw [abs_of_nonneg (by positivity), div_le_one hL0]; exact_mod_cast h)).ne'
    · norm_num
  have := telescope g hgne L
  have hp : ∏ i ∈ Finset.range L, Zf ν V ((i + 1 : ℕ) / (L : ℝ)) / Zf ν V ((i : ℕ) / (L : ℝ)) =
      ∏ i ∈ Finset.range L, g (i + 1) / g i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [hg, if_pos (show i + 1 ≤ L by omega), if_pos (show i ≤ L by omega)]
  rw [hp, this]
  simp only [hg, le_refl, if_true, Nat.zero_le]
  rw [div_self hL0.ne', Nat.cast_zero, zero_div, Zf_zero, div_one]

end Stage

section Kant

lemma kantorovich {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → ℝ)
    (hW : Measurable W) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hWa : ∀ ω, a ≤ W ω) (hWb : ∀ ω, W ω ≤ b) :
    (∫ ω, (W ω) ^ 2 ∂P) / (∫ ω, W ω ∂P) ^ 2 ≤ (a + b) ^ 2 / (4 * a * b) := by
  have hint : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable b
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha (hWa ω))]; exact hWb ω)
  have hint2 : Integrable (fun ω => (W ω) ^ 2) P := Integrable.of_bound (hW.pow_const 2).aestronglyMeasurable (b ^ 2)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (le_trans ha.le (hWa ω)) (hWb ω) 2)
  have hm : a ≤ ∫ ω, W ω ∂P := by
    calc a = ∫ _ω, a ∂P := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint hWa
  have hpt : ∀ ω, (W ω) ^ 2 ≤ (a + b) * W ω - a * b := fun ω => by nlinarith [hWa ω, hWb ω]
  have h2 : ∫ ω, (W ω) ^ 2 ∂P ≤ (a + b) * (∫ ω, W ω ∂P) - a * b := by
    calc ∫ ω, (W ω) ^ 2 ∂P ≤ ∫ ω, ((a + b) * W ω - a * b) ∂P :=
          integral_mono hint2 ((hint.const_mul _).sub (integrable_const _)) hpt
      _ = (a + b) * (∫ ω, W ω ∂P) - a * b := by
          rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul]; simp
  set m := ∫ ω, W ω ∂P
  have hm0 : 0 < m := lt_of_lt_of_le ha hm
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  rw [div_le_div_iff₀ (pow_pos hm0 2) (by positivity)]
  have key : 0 ≤ ((a + b) * m - 2 * a * b) ^ 2 := sq_nonneg _
  nlinarith [mul_pos ha (lt_of_lt_of_le ha hab)]

end Kant

section Exact
variable {A : Type} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]
  (L : ℕ) (V : A → ℝ)

def B0 : ℝ := (Real.exp (-1) + Real.exp 1) ^ 2 / (4 * Real.exp (-1) * Real.exp 1)
def eps1 (ε : ℝ) : ℝ := ε * Real.sqrt B0 / Real.exp 1

def Yr {m : ℕ} (ξ : Fin L × Fin m → A) : ℝ := ∏ i : Fin L, ((∑ j : Fin m, Real.exp (V (ξ (i, j)) / L)) / (m : ℝ))

variable {ν L V}

lemma exact_round_m (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (hε1 : 0 < eps1 ε ∧ eps1 ε < 1) (m : ℕ) (hm : ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ = m) :
    haveI : ∀ ij : Fin L × Fin m, IsProbabilityMeasure (stageM ν L V ij.1) :=
      fun ij => stage_prob hL hVm hV ij.1 ij.1.isLt.le
    3 / 4 ≤ (Measure.pi (fun ij : Fin L × Fin m => stageM ν L V ij.1)).real
      {ξ | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1} := by
  subst hm
  haveI hP : ∀ i : Fin L, IsProbabilityMeasure (stageM ν L V i) := fun i => stage_prob hL hVm hV i i.isLt.le
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hWb : ∀ x, Real.exp (-1) ≤ Real.exp (V x / L) ∧ Real.exp (V x / L) ≤ Real.exp 1 := by
    intro x
    have h1 := abs_le.1 (hV x)
    constructor <;> apply Real.exp_le_exp.2
    · rw [le_div_iff₀ hL0]; linarith
    · rw [div_le_iff₀ hL0]; linarith
  have hgm : Measurable (fun x => Real.exp (V x / L)) := Real.measurable_exp.comp (hVm.div_const _)
  have h33 := prop_33 (Measure.pi (fun i : Fin L => stageM ν L V i))
    (Measure.pi (fun ij : Fin L × Fin ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ => stageM ν L V ij.1)) L
    (fun i ω => Real.exp (V (ω i) / L))
    (fun i => hgm.comp (measurable_pi_apply i))
    (fun i => Filter.Eventually.of_forall fun ω => Real.exp_pos _)
    (fun i => Integrable.of_bound ((hgm.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
      (Real.exp 1 ^ 2) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (hWb _).2 2))
    (iIndepFun_pi (fun i => hgm.aemeasurable))
    B0 (eps1 ε) hε1
    (fun i => by
      have := kantorovich (Measure.pi (fun i : Fin L => stageM ν L V i)) (fun ω => Real.exp (V (ω i) / L))
        (hgm.comp (measurable_pi_apply i)) (Real.exp (-1)) (Real.exp 1) (Real.exp_pos _)
        (Real.exp_le_exp.2 (by norm_num)) (fun ω => (hWb _).1) (fun ω => (hWb _).2)
      simpa [B0] using this)
    (fun i j ξ => Real.exp (V (ξ (i, j)) / L))
    (iIndepFun_pi (fun ij => hgm.aemeasurable))
    (fun i j => by
      refine ⟨(hgm.comp (measurable_pi_apply _)).aemeasurable, (hgm.comp (measurable_pi_apply _)).aemeasurable, ?_⟩
      have e1 : (fun ξ : Fin L × Fin ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ → A => Real.exp (V (ξ (i, j)) / L)) =
          (fun x => Real.exp (V x / L)) ∘ (fun ξ => ξ (i, j)) := rfl
      have e2 : (fun ω : Fin L → A => Real.exp (V (ω i) / L)) = (fun x => Real.exp (V x / L)) ∘ (fun ω => ω i) := rfl
      rw [e1, e2, ← Measure.map_map hgm (measurable_pi_apply _), ← Measure.map_map hgm (measurable_pi_apply _),
        (measurePreserving_eval _ (i, j)).map_eq, (measurePreserving_eval _ i).map_eq])
  have hZ : ∫ ω, ∏ i, Real.exp (V (ω i) / L) ∂(Measure.pi (fun i : Fin L => stageM ν L V i)) = Zf ν V 1 := by
    rw [integral_fintype_prod_eq_prod (fun i x => Real.exp (V x / L)), prod_stage_mean hL hVm hV]
  simp only at h33
  rw [hZ] at h33
  exact h33

end Exact

section Consts

lemma B0_eq : B0 = ((Real.exp (-1) + Real.exp 1) / 2) ^ 2 := by
  unfold B0
  rw [mul_assoc, ← Real.exp_add]; norm_num; ring

lemma sqrtB0 : Real.sqrt B0 = (Real.exp (-1) + Real.exp 1) / 2 := by
  rw [B0_eq, Real.sqrt_sq (by positivity)]

lemma eps1_eq (ε : ℝ) : eps1 ε = ε * ((1 + Real.exp (-2)) / 2) := by
  unfold eps1; rw [sqrtB0]
  have h1 : Real.exp (-1) = Real.exp (-2) * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [h1]; field_simp; ring

lemma eps1_bounds (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : 0 < eps1 ε ∧ eps1 ε < 1 ∧ eps1 ε < ε := by
  rw [eps1_eq]
  have h2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have h0 : 0 < Real.exp (-2) := Real.exp_pos _
  have h3 : 0 < (1 + Real.exp (-2)) / 2 := by linarith
  refine ⟨mul_pos hε.1 h3, ?_, ?_⟩ <;> nlinarith

lemma m_eq (L : ℕ) (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    ⌈16 * B0 * (L : ℝ) / (eps1 ε) ^ 2⌉₊ = productSamples L ε := by
  unfold productSamples
  congr 1
  have hB : 0 < B0 := by rw [B0_eq]; positivity
  have he : (eps1 ε) ^ 2 = ε ^ 2 * B0 / Real.exp 1 ^ 2 := by
    unfold eps1; rw [div_pow, mul_pow, Real.sq_sqrt hB.le]
  rw [he, show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  have hε0 : ε ≠ 0 := hε.1.ne'
  field_simp

end Consts

section TV
variable {A : Type} [MeasurableSpace A]

lemma tv_bdd (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove {r | ∃ E : Set A, MeasurableSet E ∧ r = |μ.real E - ν.real E|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨E, hE, rfl⟩
  rw [abs_le]
  have h1 := measureReal_le_one (μ := μ) (s := E)
  have h2 := measureReal_le_one (μ := ν) (s := E)
  constructor <;> linarith [measureReal_nonneg (μ := μ) (s := E), measureReal_nonneg (μ := ν) (s := E)]

lemma le_tv (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : Set A) (hE : MeasurableSet E) :
    |μ.real E - ν.real E| ≤ tv μ ν :=
  le_csSup (tv_bdd μ ν) ⟨E, hE, rfl⟩

lemma tv_nonneg (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ tv μ ν :=
  (abs_nonneg _).trans (le_tv μ ν ∅ MeasurableSet.empty)

end TV

section TV2
variable {A : Type} [MeasurableSpace A]

lemma prod_real_symm {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (E : Set (X × Y)) (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ y, (μ.real ((fun x => (x, y)) ⁻¹' E)) ∂ρ := by
  rw [Measure.real, Measure.prod_apply_symm hE, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_right hE).aemeasurable
  · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _

lemma prod_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ρ : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] (E : Set (X × Y)) (hE : MeasurableSet E) :
    (μ.prod ρ).real E = ∫ x, (ρ.real (Prod.mk x ⁻¹' E)) ∂μ := by
  rw [Measure.real, Measure.prod_apply hE, ← integral_toReal]
  · rfl
  · exact (measurable_measure_prodMk_left hE).aemeasurable
  · exact Filter.Eventually.of_forall fun y => measure_lt_top _ _

lemma abs_int_le {X : Type} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ] (f : X → ℝ)
    (hf : Measurable f) (c : ℝ) (hc : ∀ x, |f x| ≤ c) : |(∫ x, f x ∂ρ)| ≤ c := by
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ x, |f x| ∂ρ ≤ ∫ _x, c ∂ρ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall hc)
    _ = c := by simp

lemma pi_diff_fin : ∀ (n : ℕ) (μ ν : Fin n → Measure A) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (E : Set (Fin n → A)), MeasurableSet E →
    |(Measure.pi μ).real E - (Measure.pi ν).real E| ≤ ∑ i, tv (μ i) (ν i) := by
  intro n
  induction n with
  | zero =>
    intro μ ν hμ hν E hE
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν]; simp
  | succ n ih =>
    intro μ ν hμ hν E hE
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) (Fin.last n)
    have hmμ := measurePreserving_piFinSuccAbove μ (Fin.last n)
    have hmν := measurePreserving_piFinSuccAbove ν (Fin.last n)
    have hE' : MeasurableSet (e.symm ⁻¹' E) := e.symm.measurable hE
    have hpre : e ⁻¹' (e.symm ⁻¹' E) = E := by ext x; simp
    have h1 : (Measure.pi μ).real E = ((μ (Fin.last n)).prod (Measure.pi fun j => μ ((Fin.last n).succAbove j))).real
        (e.symm ⁻¹' E) := by
      rw [Measure.real, Measure.real, ← hmμ.measure_preimage hE'.nullMeasurableSet, hpre]
    have h2 : (Measure.pi ν).real E = ((ν (Fin.last n)).prod (Measure.pi fun j => ν ((Fin.last n).succAbove j))).real
        (e.symm ⁻¹' E) := by
      rw [Measure.real, Measure.real, ← hmν.measure_preimage hE'.nullMeasurableSet, hpre]
    set Rμ := Measure.pi fun j => μ ((Fin.last n).succAbove j)
    set Rν := Measure.pi fun j => ν ((Fin.last n).succAbove j)
    set F := e.symm ⁻¹' E
    -- triangle
    have t1 : |((μ (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rμ).real F| ≤ tv (μ (Fin.last n)) (ν (Fin.last n)) := by
      rw [prod_real_symm _ _ F hE', prod_real_symm _ _ F hE', ← integral_sub]
      · apply abs_int_le
        · exact (measurable_measure_prodMk_right hE').ennreal_toReal.sub (measurable_measure_prodMk_right hE').ennreal_toReal
        · intro y; exact le_tv _ _ _ (measurable_prodMk_right hE')
      · exact Integrable.of_bound (measurable_measure_prodMk_right hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      · exact Integrable.of_bound (measurable_measure_prodMk_right hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    have t2 : |((ν (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rν).real F| ≤
        ∑ j : Fin n, tv (μ ((Fin.last n).succAbove j)) (ν ((Fin.last n).succAbove j)) := by
      rw [prod_real _ _ F hE', prod_real _ _ F hE', ← integral_sub]
      · apply abs_int_le
        · exact (measurable_measure_prodMk_left hE').ennreal_toReal.sub (measurable_measure_prodMk_left hE').ennreal_toReal
        · intro x; exact ih _ _ (fun j => hμ _) (fun j => hν _) _ (measurable_prodMk_left hE')
      · exact Integrable.of_bound (measurable_measure_prodMk_left hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      · exact Integrable.of_bound (measurable_measure_prodMk_left hE').ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [h1, h2, Fin.sum_univ_castSucc]
    simp only [Fin.succAbove_last] at t2
    calc _ ≤ |((μ (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rμ).real F| +
          |((ν (Fin.last n)).prod Rμ).real F - ((ν (Fin.last n)).prod Rν).real F| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

end TV2

section TV3
variable {A : Type} [MeasurableSpace A]

lemma pi_diff {ι : Type} [Fintype ι] [DecidableEq ι] (μ ν : ι → Measure A) (hμ : ∀ i, IsProbabilityMeasure (μ i))
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (E : Set (ι → A)) (hE : MeasurableSet E) :
    |(Measure.pi μ).real E - (Measure.pi ν).real E| ≤ ∑ i, tv (μ i) (ν i) := by
  set e := (Fintype.equivFin ι).symm
  have hmμ := measurePreserving_piCongrLeft (α := fun _ : ι => A) (μ := μ) e
  have hmν := measurePreserving_piCongrLeft (α := fun _ : ι => A) (μ := ν) e
  set Φ := MeasurableEquiv.piCongrLeft (fun _ : ι => A) e
  have hE' : MeasurableSet (Φ ⁻¹' E) := Φ.measurable hE
  have h1 : (Measure.pi μ).real E = (Measure.pi fun j => μ (e j)).real (Φ ⁻¹' E) := by
    rw [Measure.real, Measure.real, hmμ.measure_preimage hE.nullMeasurableSet]
  have h2 : (Measure.pi ν).real E = (Measure.pi fun j => ν (e j)).real (Φ ⁻¹' E) := by
    rw [Measure.real, Measure.real, hmν.measure_preimage hE.nullMeasurableSet]
  rw [h1, h2]
  refine (pi_diff_fin _ (fun j => μ (e j)) (fun j => ν (e j)) (fun j => hμ _) (fun j => hν _) _ hE').trans
    (le_of_eq ?_)
  exact Equiv.sum_comp e (fun i => tv (μ i) (ν i))

end TV3

section Approx
variable {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {L : ℕ} {V : A → ℝ}

lemma good_meas (ε : ℝ) (m : ℕ) (hVm : Measurable V) :
    MeasurableSet {ξ : Fin L × Fin m → A | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1} := by
  have hY : Measurable (fun ξ : Fin L × Fin m → A => Yr L V ξ) := by
    unfold Yr
    apply Finset.measurable_prod; intro i _
    apply Measurable.div_const
    apply Finset.measurable_sum; intro j _
    exact Real.measurable_exp.comp ((hVm.comp (measurable_pi_apply _)).div_const _)
  exact (measurableSet_le measurable_const hY).inter (measurableSet_le hY measurable_const)

lemma approx_round (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (approx : Fin L → Measure A) (hap : ∀ i, IsProbabilityMeasure (approx i))
    (htv : ∀ i : Fin L, tv (approx i) (stageM ν L V i) ≤ 1 / (8 * (baseSamples L ε : ℝ))) :
    5 / 8 ≤ (Measure.pi (fun ij : Fin L × Fin (productSamples L ε) => approx ij.1)).real
      {ξ | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1} := by
  have hb := eps1_bounds ε hε
  have hex := exact_round_m (ν := ν) hL hVm hV ε hε ⟨hb.1, hb.2.1⟩ _ (m_eq L ε hε)
  haveI : ∀ ij : Fin L × Fin (productSamples L ε), IsProbabilityMeasure (stageM ν L V ij.1) :=
    fun ij => stage_prob hL hVm hV ij.1 ij.1.isLt.le
  have hd := pi_diff (fun ij : Fin L × Fin (productSamples L ε) => approx ij.1)
    (fun ij => stageM ν L V ij.1) (fun ij => hap _) (fun ij => stage_prob hL hVm hV ij.1 ij.1.isLt.le) _
    (good_meas (ν := ν) ε _ hVm)
  have hsum : ∑ ij : Fin L × Fin (productSamples L ε), tv (approx ij.1) (stageM ν L V ij.1) ≤ 1 / 8 := by
    calc ∑ ij : Fin L × Fin (productSamples L ε), tv (approx ij.1) (stageM ν L V ij.1)
        ≤ ∑ _ij : Fin L × Fin (productSamples L ε), 1 / (8 * (baseSamples L ε : ℝ)) :=
          Finset.sum_le_sum fun ij _ => htv ij.1
      _ = 1 / 8 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          unfold baseSamples
          have hL0 : (0:ℝ) < L := by exact_mod_cast hL
          have hm : 0 < productSamples L ε := by
            unfold productSamples
            exact Nat.ceil_pos.2 (div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 2)) hL0) (pow_pos hε.1 2))
          have hm' : (0:ℝ) < productSamples L ε := by exact_mod_cast hm
          push_cast
          field_simp
  have := abs_le.1 (hd.trans hsum)
  linarith [this.1]

end Approx

section Hoeff
variable {X : Type} [MeasurableSpace X]

lemma rounds_hoeff (Pv : Measure X) [IsProbabilityMeasure Pv] (G : Set X) (hG : MeasurableSet G)
    (hp : 5 / 8 ≤ Pv.real G) (c r : ℕ) (hr : r = 2 * c + 1) (δ : ℝ) (hδ : 0 < δ)
    (hc : 16 * Real.log (1 / δ) ≤ c) :
    (Measure.pi (fun _ : Fin r => Pv)).real
      {ξ | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c} ≤ δ := by
  set Q := Measure.pi (fun _ : Fin r => Pv)
  set p := Pv.real G
  have hI : Measurable (G.indicator (fun _ => (1:ℝ))) := measurable_const.indicator hG
  set Y : Fin r → (Fin r → X) → ℝ := fun ρ ξ => -(G.indicator (fun _ => (1:ℝ)) (ξ ρ)) + p with hY
  have hindep : iIndepFun Y Q := by
    have := iIndepFun_pi (μ := fun _ : Fin r => Pv) (X := fun _ x => -(G.indicator (fun _ => (1:ℝ)) x) + p)
      (fun _ => (hI.neg.add_const _).aemeasurable)
    exact this
  have hmean : ∀ ρ, Q[fun ξ => -(G.indicator (fun _ => (1:ℝ)) (ξ ρ))] = -p := by
    intro ρ
    rw [integral_comp_eval (μ := fun _ : Fin r => Pv) (i := ρ) (f := fun x => -(G.indicator (fun _ => (1:ℝ)) x))
      hI.neg.aestronglyMeasurable, integral_neg, integral_indicator_const (1:ℝ) hG, smul_eq_mul, mul_one]
  have hsub : ∀ ρ ∈ Finset.univ, HasSubgaussianMGF (Y ρ) ((‖(0:ℝ) - (-1)‖₊ / 2) ^ 2) Q := by
    intro ρ _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := Q) (X := fun ξ => -(G.indicator (fun _ => (1:ℝ)) (ξ ρ)))
      (a := -1) (b := 0) (hI.neg.comp (measurable_pi_apply ρ)).aemeasurable
      (Filter.Eventually.of_forall fun ξ => by
        simp only [Set.mem_Icc]
        by_cases h : ξ ρ ∈ G <;> simp [h])
    rw [hmean ρ] at h
    refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hY]; ring
  have hr8 : (0:ℝ) ≤ r / 8 := by positivity
  have hH := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsub hr8
  have hsubset : {ξ : Fin r → X | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c} ⊆
      {ξ | (r : ℝ) / 8 ≤ ∑ ρ ∈ Finset.univ, Y ρ ξ} := by
    intro ξ hξ
    simp only [Set.mem_setOf_eq] at hξ ⊢
    simp only [hY, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrc : (r : ℝ) = 2 * c + 1 := by rw [hr]; push_cast; ring
    rw [hrc] at ⊢
    nlinarith
  refine (measureReal_mono hsubset (measure_ne_top _ _)).trans (hH.trans ?_)
  -- exp(-(r/8)^2/(2 * r * 1/4)) ≤ δ
  have hsumc : ((∑ _ρ : Fin r, (‖(0:ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) : ℝ) = r / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have : ‖(0:ℝ) - (-1)‖ = 1 := by simp
    rw [this]; ring
  rw [hsumc]
  have hr0 : (0:ℝ) < r := by rw [hr]; positivity
  have e : -((r:ℝ) / 8) ^ 2 / (2 * ((r:ℝ) / 4)) = -((r:ℝ) / 32) := by field_simp; ring
  rw [e]
  have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
  have hrc : (2 * c : ℝ) ≤ r := by rw [hr]; push_cast; linarith
  calc Real.exp (-((r:ℝ) / 32)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 (by linarith)
    _ = δ := Real.exp_log hδ

end Hoeff

section Bucket

/-- prefix counts -/
def Fc {r : ℕ} (Bk : Fin r → ℕ) (b : ℕ) : ℕ := (Finset.univ.filter (fun ρ => Bk ρ ≤ b)).card
def ansB {r : ℕ} (Bk : Fin r → ℕ) (NB h : ℕ) : ℕ := ((Finset.range NB).filter (fun b => Fc Bk b < h)).card

lemma Fc_mono {r : ℕ} (Bk : Fin r → ℕ) {a b : ℕ} (hab : a ≤ b) : Fc Bk a ≤ Fc Bk b :=
  Finset.card_le_card (fun ρ hρ => by simp only [Finset.mem_filter] at hρ ⊢; exact ⟨hρ.1, hρ.2.trans hab⟩)

lemma ansB_spec {r : ℕ} (Bk : Fin r → ℕ) (NB h : ℕ) (hB : ∀ ρ, Bk ρ < NB) (hh : h ≤ r) :
    h ≤ Fc Bk (ansB Bk NB h) ∧ (∀ b < ansB Bk NB h, Fc Bk b < h) := by
  classical
  set S := (Finset.range NB).filter (fun b => Fc Bk b < h) with hS
  have hans : ansB Bk NB h = S.card := rfl
  rw [hans]
  have hseg : ∀ b, b ∈ S ↔ b < NB ∧ Fc Bk b < h := by intro b; simp [hS]
  rcases Nat.eq_zero_or_pos NB with h0 | h0
  · have hr : r = 0 := by
      rcases Nat.eq_zero_or_pos r with hr | hr
      · exact hr
      · exact absurd (hB ⟨0, hr⟩) (by omega)
    have hS0 : S = ∅ := by ext b; rw [hseg]; simp; omega
    rw [hS0]; simp; omega
  have hfull : Fc Bk (NB - 1) = r := by
    unfold Fc
    rw [Finset.filter_true_of_mem (fun ρ _ => by have := hB ρ; omega), Finset.card_univ, Fintype.card_fin]
  have hdown : ∀ a b, a ≤ b → b ∈ S → a ∈ S := by
    intro a b hab hb
    rw [hseg] at hb ⊢
    exact ⟨by omega, lt_of_le_of_lt (Fc_mono Bk hab) hb.2⟩
  have hSeq : S = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      rw [Finset.mem_range]
      by_contra hc
      push_neg at hc
      have hsub : Finset.range (S.card + 1) ⊆ S := fun a ha => hdown a b (by rw [Finset.mem_range] at ha; omega) hb
      have := Finset.card_le_card hsub
      simp at this
    · simp
  constructor
  · by_contra hc
    push_neg at hc
    have hlt : S.card < NB := by
      by_contra hn
      push_neg at hn
      have := Fc_mono Bk (show NB - 1 ≤ S.card by omega)
      omega
    have hmem : S.card ∈ S := (hseg _).2 ⟨hlt, hc⟩
    rw [hSeq] at hmem
    simp at hmem
  · intro b hb
    have : b ∈ S := by rw [hSeq]; simpa using hb
    exact ((hseg b).1 this).2

lemma pigeon {r : ℕ} (S T : Finset (Fin r)) (hST : r < S.card + T.card) : ∃ ρ, ρ ∈ S ∧ ρ ∈ T := by
  by_contra hc
  push_neg at hc
  have hd : Disjoint S T := Finset.disjoint_left.2 fun ρ h1 h2 => hc ρ h1 h2
  have := Finset.card_union_of_disjoint hd
  have h2 : (S ∪ T).card ≤ r := (Finset.card_le_univ _).trans (by simp)
  omega

end Bucket

section Bucket2

lemma out_bounds (r c : ℕ) (hr : r = 2 * c + 1) (Y : Fin r → ℝ) (L w Z e1 : ℝ) (hw : 0 < w) (hZ : 0 < Z)
    (he1 : e1 < 1) (hY : ∀ ρ, 0 < Y ρ) (hYL : ∀ ρ, 0 ≤ Real.log (Y ρ) + L) (NB : ℕ)
    (hB : ∀ ρ, ⌊(Real.log (Y ρ) + L) / w⌋₊ < NB)
    (hgood : c + 1 ≤ (Finset.univ.filter (fun ρ => (1 - e1) * Z ≤ Y ρ ∧ Y ρ ≤ (1 + e1) * Z)).card) :
    (1 - e1) * Z * Real.exp (-w) ≤
        Real.exp (w * (ansB (fun ρ => ⌊(Real.log (Y ρ) + L) / w⌋₊) NB (c + 1) : ℝ) - L) ∧
      Real.exp (w * (ansB (fun ρ => ⌊(Real.log (Y ρ) + L) / w⌋₊) NB (c + 1) : ℝ) - L) ≤ (1 + e1) * Z := by
  classical
  set Bk : Fin r → ℕ := fun ρ => ⌊(Real.log (Y ρ) + L) / w⌋₊ with hBk
  set ans := ansB Bk NB (c + 1) with hans
  obtain ⟨hs1, hs2⟩ := ansB_spec Bk NB (c + 1) hB (by omega)
  set Gd := Finset.univ.filter (fun ρ => (1 - e1) * Z ≤ Y ρ ∧ Y ρ ≤ (1 + e1) * Z)
  constructor
  · -- a good round with bucket ≤ ans
    have h1' : c + 1 ≤ (Finset.univ.filter (fun ρ => Bk ρ ≤ ans)).card := hs1
    obtain ⟨ρ, h1, h2⟩ := pigeon (Finset.univ.filter (fun ρ => Bk ρ ≤ ans)) Gd (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gd] at h1 h2
    have hfl := Nat.lt_floor_add_one ((Real.log (Y ρ) + L) / w)
    have hb : ((Bk ρ : ℕ) : ℝ) ≤ ans := by exact_mod_cast h1
    have hlt : Real.log (Y ρ) + L < w * (ans + 1) := by
      rw [div_lt_iff₀ hw] at hfl
      have : ((⌊(Real.log (Y ρ) + L) / w⌋₊ : ℕ) : ℝ) + 1 ≤ ans + 1 := by linarith
      nlinarith
    have hpos : 0 < (1 - e1) * Z := mul_pos (by linarith) hZ
    have hlog : Real.log ((1 - e1) * Z) ≤ Real.log (Y ρ) := Real.log_le_log hpos h2.1
    calc (1 - e1) * Z * Real.exp (-w) = Real.exp (Real.log ((1 - e1) * Z) - w) := by
          rw [Real.exp_sub, Real.exp_log hpos, Real.exp_neg, div_eq_mul_inv]
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  · -- a good round with bucket ≥ ans
    have hcard : c + 1 ≤ (Finset.univ.filter (fun ρ => ans ≤ Bk ρ)).card := by
      rcases Nat.eq_zero_or_pos ans with h0 | h0
      · rw [h0, Finset.filter_true_of_mem (fun ρ _ => Nat.zero_le _), Finset.card_univ, Fintype.card_fin]; omega
      · have hlt := hs2 (ans - 1) (by omega)
        have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
          (p := fun ρ => Bk ρ ≤ ans - 1)
        have heq : Finset.univ.filter (fun ρ => ¬ Bk ρ ≤ ans - 1) = Finset.univ.filter (fun ρ => ans ≤ Bk ρ) := by
          ext ρ; simp; omega
        rw [heq, Finset.card_univ, Fintype.card_fin] at hsplit
        have hlt' : (Finset.univ.filter (fun ρ => Bk ρ ≤ ans - 1)).card < c + 1 := hlt
        omega
    obtain ⟨ρ, h1, h2⟩ := pigeon (Finset.univ.filter (fun ρ => ans ≤ Bk ρ)) Gd (by omega)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Gd] at h1 h2
    have hfl := Nat.floor_le (div_nonneg (hYL ρ) hw.le)
    have hb : (ans : ℝ) ≤ ((Bk ρ : ℕ) : ℝ) := by exact_mod_cast h1
    have hle : w * ans ≤ Real.log (Y ρ) + L := by
      have : w * ((Bk ρ : ℕ) : ℝ) ≤ Real.log (Y ρ) + L := by
        rw [le_div_iff₀ hw] at hfl; linarith
      nlinarith
    calc Real.exp (w * ans - L) ≤ Real.exp (Real.log (Y ρ)) := Real.exp_le_exp.2 (by linarith)
      _ = Y ρ := Real.exp_log (hY ρ)
      _ ≤ _ := h2.2

end Bucket2

section Joint
variable {A : Type} [MeasurableSpace A] {L : ℕ}

def box_fss {B : Type} [Fintype B] (μ : Measure (B → A)) [IsProbabilityMeasure μ] :
    μ.FiniteSpanningSetsIn (Set.pi Set.univ '' Set.pi Set.univ fun _ : B => {s : Set A | MeasurableSet s}) :=
  ⟨fun _ => Set.univ, fun _ => ⟨fun _ => Set.univ, fun _ _ => MeasurableSet.univ, Set.pi_univ _⟩,
    fun _ => measure_lt_top _ _, Set.iUnion_const _⟩

lemma joint_law {m r : ℕ} (approx : Fin L → Measure A) (hap : ∀ i, IsProbabilityMeasure (approx i))
    (T : Fin r → Fin L × Fin m → ℕ) (hT : ∀ a b c d, T a b = T c d → a = c ∧ b = d) :
    (oracleTapeLaw approx).map (fun ω => fun ρ (ij : Fin L × Fin m) => ω (T ρ ij) ij.1) =
      Measure.pi (fun _ : Fin r => Measure.pi (fun ij : Fin L × Fin m => approx ij.1)) := by
  classical
  have hmeas : Measurable (fun (ω : ℕ → Fin L → A) => fun ρ (ij : Fin L × Fin m) => ω (T ρ ij) ij.1) := by
    apply measurable_pi_lambda; intro ρ
    apply measurable_pi_lambda; intro ij
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  symm
  apply Measure.pi_eq_generateFrom (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun ρ => box_fss _)
  intro s hs
  choose t ht hst using hs
  -- the preimage is a cylinder
  set Tim : Finset ℕ := Finset.univ.image (fun p : Fin r × (Fin L × Fin m) => T p.1 p.2) with hTim
  set Cyl : ℕ → Set (Fin L → A) := fun n => {v | ∀ p : Fin r × (Fin L × Fin m), T p.1 p.2 = n → v p.2.1 ∈ t p.1 p.2}
  have hpre : (fun (ω : ℕ → Fin L → A) => fun ρ (ij : Fin L × Fin m) => ω (T ρ ij) ij.1) ⁻¹' (Set.pi Set.univ s) =
      Set.pi (↑Tim) Cyl := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Cyl]
    constructor
    · intro h n hn p hp
      have := h p.1
      rw [← hst p.1] at this
      simp only [Set.mem_pi, Set.mem_univ, true_implies] at this
      rw [← hp]; exact this p.2
    · intro h ρ
      rw [← hst ρ]
      simp only [Set.mem_pi, Set.mem_univ, true_implies]
      intro ij
      have hn : T ρ ij ∈ (↑Tim : Set ℕ) := Finset.mem_coe.2 (Finset.mem_image.2 ⟨(ρ, ij), Finset.mem_univ _, rfl⟩)
      exact h _ hn (ρ, ij) rfl
  have hCyl : ∀ p : Fin r × (Fin L × Fin m), Cyl (T p.1 p.2) = (fun v : Fin L → A => v p.2.1) ⁻¹' t p.1 p.2 := by
    intro p; ext v
    simp only [Cyl, Set.mem_setOf_eq, Set.mem_preimage]
    constructor
    · intro h; exact h p rfl
    · intro h q hq
      obtain ⟨h1, h2⟩ := hT _ _ _ _ hq
      have hq' : q = p := Prod.ext h1 h2
      subst hq'; exact h
  have hCm : ∀ n ∈ Tim, MeasurableSet (Cyl n) := by
    intro n hn
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hn
    rw [hCyl p]; exact measurable_pi_apply _ (ht p.1 p.2 (Set.mem_univ _))
  have hI := Measure.infinitePi_pi (μ := fun _ : ℕ => Measure.pi approx) hCm
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi fun ρ => by
    rw [← hst ρ]; exact MeasurableSet.univ_pi (fun ij => ht ρ ij (Set.mem_univ _))), hpre, oracleTapeLaw]
  erw [hI]
  rw [Finset.prod_image (fun p _ q _ h => Prod.ext (hT _ _ _ _ h).1 (hT _ _ _ _ h).2)]
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro ρ _
  rw [← hst ρ, Measure.pi_pi]
  apply Finset.prod_congr rfl; intro ij _
  have hm : MeasurableSet (t ρ ij) := ht ρ ij (Set.mem_univ _)
  rw [hCyl (ρ, ij)]
  show (Measure.pi approx) ((fun v : Fin L → A => v ij.1) ⁻¹' t ρ ij) = _
  rw [← Measure.map_apply (measurable_pi_apply _) hm, (measurePreserving_eval _ ij.1).map_eq]

end Joint

section ProbMain
variable {A : Type} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {L : ℕ} {V : A → ℝ}

lemma eps_arith (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : 1 - ε ≤ (1 - eps1 ε) * Real.exp (-(ε / 5)) := by
  rw [eps1_eq]
  have h2 : Real.exp (-2) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (2:ℝ)
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have he : 1 - ε / 5 ≤ Real.exp (-(ε / 5)) := by have := Real.add_one_le_exp (-(ε / 5)); linarith
  have h0 : 0 < Real.exp (-2) := Real.exp_pos _
  have ha : (1 + Real.exp (-2)) / 2 ≤ 3 / 4 := by linarith
  have ha0 : 0 ≤ (1 + Real.exp (-2)) / 2 := by positivity
  have hpos : 0 ≤ 1 - ε * ((1 + Real.exp (-2)) / 2) := by nlinarith
  have hp2 : 0 ≤ ε * ((1 + Real.exp (-2)) / 2) * (ε / 5) := mul_nonneg (mul_nonneg hε.1.le ha0) (by linarith)
  calc 1 - ε ≤ (1 - ε * ((1 + Real.exp (-2)) / 2)) * (1 - ε / 5) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left he hpos

lemma prob_main (hL : 1 ≤ L) (hVm : Measurable V) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ε δ : ℝ)
    (hε : 0 < ε ∧ ε < 1) (hδ : 0 < δ ∧ δ < 1)
    (approx : Fin L → Measure A) (hap : ∀ i, IsProbabilityMeasure (approx i))
    (htv : ∀ i : Fin L, tv (approx i) (stageM ν L V i) ≤ 1 / (8 * (baseSamples L ε : ℝ)))
    (c r : ℕ) (hr : r = 2 * c + 1) (hc : 16 * Real.log (1 / δ) ≤ c)
    (T : Fin r → Fin L × Fin (productSamples L ε) → ℕ) (hT : ∀ a b c d, T a b = T c d → a = c ∧ b = d)
    (S : Set (ℕ → Fin L → A)) (hS : MeasurableSet S)
    (hgood : ∀ ω, c + 1 ≤ (Finset.univ.filter (fun ρ : Fin r =>
        (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V (fun ij => ω (T ρ ij) ij.1) ∧
        Yr L V (fun ij => ω (T ρ ij) ij.1) ≤ (1 + eps1 ε) * Zf ν V 1)).card → ω ∈ S) :
    1 - δ ≤ (oracleTapeLaw approx).real S := by
  classical
  haveI := hap
  haveI : IsProbabilityMeasure (oracleTapeLaw approx) := by unfold oracleTapeLaw; infer_instance
  set G := {ξ : Fin L × Fin (productSamples L ε) → A | (1 - eps1 ε) * Zf ν V 1 ≤ Yr L V ξ ∧ Yr L V ξ ≤ (1 + eps1 ε) * Zf ν V 1}
  have hG : MeasurableSet G := good_meas ε _ hVm
  set Pv := Measure.pi (fun ij : Fin L × Fin (productSamples L ε) => approx ij.1)
  have hp : 5 / 8 ≤ Pv.real G := approx_round hL hVm hV ε hε approx hap htv
  have hH := rounds_hoeff Pv G hG hp c r hr δ hδ.1 hc
  set Ξ := fun (ω : ℕ → Fin L → A) => fun ρ (ij : Fin L × Fin (productSamples L ε)) => ω (T ρ ij) ij.1
  have hΞm : Measurable Ξ := by
    apply measurable_pi_lambda; intro ρ
    apply measurable_pi_lambda; intro ij
    exact (measurable_pi_apply _).comp (measurable_pi_apply _)
  have hlaw := joint_law approx hap T hT
  set Bad := {ξ : Fin r → Fin L × Fin (productSamples L ε) → A | (∑ ρ, G.indicator (fun _ => (1:ℝ)) (ξ ρ)) ≤ c}
  have hBad : MeasurableSet Bad := by
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_sum; intro ρ _
    exact (measurable_const.indicator hG).comp (measurable_pi_apply ρ)
  -- complement of S is inside the preimage of Bad
  have hsub : Sᶜ ⊆ Ξ ⁻¹' Bad := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Bad]
    by_contra hc'
    push_neg at hc'
    apply hω
    apply hgood
    have hsum : (∑ ρ, G.indicator (fun _ => (1:ℝ)) (Ξ ω ρ)) =
        ((Finset.univ.filter (fun ρ : Fin r => Ξ ω ρ ∈ G)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl; intro ρ _
      by_cases h : Ξ ω ρ ∈ G <;> simp [h]
    rw [hsum] at hc'
    have : c < (Finset.univ.filter (fun ρ : Fin r => Ξ ω ρ ∈ G)).card := by exact_mod_cast hc'
    simpa [G, Ξ] using this
  have hmeasBad : (oracleTapeLaw approx).real (Ξ ⁻¹' Bad) ≤ δ := by
    rw [Measure.real, ← Measure.map_apply hΞm hBad, hlaw]; exact hH
  have hcompl : (oracleTapeLaw approx).real Sᶜ ≤ δ :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans hmeasBad
  rw [measureReal_compl hS] at hcompl
  simp at hcompl
  linarith

end ProbMain

end TFIMPhaseDiagram.Classical.P16


-- ===== Solutions/P16Base.lean =====

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.P16P
open MatMulTimeLP TFIMPhaseDiagram.Classical

/-- semantics of one instruction -/
def stepI : RAMInstruction → Tape → ℕ → State → State
  | .core (.rconst i c), _, _, s => ⟨s.pc + 1, Function.update s.R i c, s.N⟩
  | .core (.radd i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j + s.R k), s.N⟩
  | .core (.rsub i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j - s.R k), s.N⟩
  | .core (.rmul i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j * s.R k), s.N⟩
  | .core (.rdiv i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j / s.R k), s.N⟩
  | .core (.rsqrt i j), _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.sqrt (s.R j)), s.N⟩
  | .core (.rload i j), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R (s.N j)), s.N⟩
  | .core (.rstore i j), _, _, s => ⟨s.pc + 1, Function.update s.R (s.N i) (s.R j), s.N⟩
  | .core (.nconst i m), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i m⟩
  | .core (.nadd i j k), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j + s.N k)⟩
  | .core (.nsub i j k), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j - s.N k)⟩
  | .core (.nload i j), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N (s.N j))⟩
  | .core (.nstore i j), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N (s.N i) (s.N j)⟩
  | .core (.rblt i j l), _, _, s => if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | .core (.nblt i j l), _, _, s => if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | .core (.gauss i), ω, t, s => ⟨s.pc + 1, Function.update s.R i (ω t).1, s.N⟩
  | .core (.unif i), ω, t, s => ⟨s.pc + 1, Function.update s.R i (ω t).2, s.N⟩
  | .core .halt, _, _, s => s
  | .exp i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.exp (s.R j)), s.N⟩
  | .log i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.log (s.R j)), s.N⟩
  | .truncate i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Int.floor (s.R j)), s.N⟩
  | .toIndex i j, _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (Nat.floor (s.R j))⟩
  | .fromIndex i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (s.N j), s.N⟩

lemma core_get (P : RAMProgram) (n : ℕ) (i : Instr) (h : P[n]? = some (.core i)) :
    (coreProjection P)[n]? = some i := by
  unfold coreProjection
  rw [List.getElem?_map, h]
  rfl

lemma ramStep_eq (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (ins : RAMInstruction)
    (h : P[s.pc]? = some ins) : ramStep P ω t s = stepI ins ω t s := by
  cases ins with
  | core i =>
    have hc := core_get P s.pc i h
    unfold ramStep
    rw [h]
    simp only
    unfold MatMulTimeLP.step
    rw [hc]
    cases i <;> rfl
  | exp i j => unfold ramStep; rw [h]; rfl
  | log i j => unfold ramStep; rw [h]; rfl
  | truncate i j => unfold ramStep; rw [h]; rfl
  | toIndex i j => unfold ramStep; rw [h]; rfl
  | fromIndex i j => unfold ramStep; rw [h]; rfl


/-- straight-line instructions: no jumps, no halt -/
def straight : RAMInstruction → Prop
  | .core (.rblt _ _ _) => False
  | .core (.nblt _ _ _) => False
  | .core .halt => False
  | _ => True

lemma stepI_pc (ins : RAMInstruction) (h : straight ins) (ω : Tape) (t : ℕ) (s : State) :
    (stepI ins ω t s).pc = s.pc + 1 := by
  cases ins with
  | core i => cases i <;> simp_all [stepI, straight]
  | _ => rfl


section Oracle
variable {A : Type} {L : ℕ} (V : A → ℝ) (ω : ℕ → Fin L → A)

def charge : RAMInstruction → ℕ
  | .core .halt => 0
  | _ => 1

def ostepI : OracleInstruction → ℕ → OracleState A → OracleState A
  | .core j, t, s => ⟨stepI j (fun _ => (0, 0)) t s.machine, s.points, s.samples, s.evaluations, s.arithmetic + charge j⟩
  | .sample dst src, t, s =>
    if h : s.machine.N src < L then
      ⟨⟨s.machine.pc + 1, s.machine.R, s.machine.N⟩, Function.update s.points dst (some (ω t ⟨s.machine.N src, h⟩)),
        s.samples + 1, s.evaluations, s.arithmetic⟩
    else ⟨⟨s.machine.pc + 1, s.machine.R, s.machine.N⟩, s.points, s.samples, s.evaluations, s.arithmetic⟩
  | .evaluate dst src, _, s =>
    ⟨⟨s.machine.pc + 1, Function.update s.machine.R dst (match s.points src with | some x => V x | none => 0),
      s.machine.N⟩, s.points, s.samples, s.evaluations + 1, s.arithmetic⟩

lemma ostep_eq (P : OracleProgram) (t : ℕ) (s : OracleState A) (ins : OracleInstruction)
    (h : P[s.machine.pc]? = some ins) : oracleStep P V ω t s = ostepI V ω ins t s := by
  cases ins with
  | core j =>
    have hc : (oracleProjection P)[s.machine.pc]? = some j := by
      unfold oracleProjection; rw [List.getElem?_map, h]; rfl
    unfold oracleStep; rw [h]; simp only
    rw [ramStep_eq _ _ _ _ _ hc]
    rfl
  | sample dst src => unfold oracleStep; rw [h]; rfl
  | evaluate dst src => unfold oracleStep; rw [h]; rfl

def oexec (P : OracleProgram) : ℕ → OracleState A → ℕ → OracleState A
  | _, s, 0 => s
  | t, s, n + 1 => oexec P (t + 1) (oracleStep P V ω t s) n

lemma oexec_zero (P : OracleProgram) (t : ℕ) (s : OracleState A) : oexec V ω P t s 0 = s := rfl
lemma oexec_succ (P : OracleProgram) (t : ℕ) (s : OracleState A) (n : ℕ) :
    oexec V ω P t s (n + 1) = oexec V ω P (t + 1) (oracleStep P V ω t s) n := rfl
lemma oexec_one (P : OracleProgram) (t : ℕ) (s : OracleState A) : oexec V ω P t s 1 = oracleStep P V ω t s := rfl
lemma oexec_two (P : OracleProgram) (t : ℕ) (s : OracleState A) :
    oexec V ω P t s 2 = oracleStep P V ω (t + 1) (oracleStep P V ω t s) := rfl

lemma oexec_add (P : OracleProgram) (t : ℕ) (s : OracleState A) (m n : ℕ) :
    oexec V ω P t s (m + n) = oexec V ω P (t + m) (oexec V ω P t s m) n := by
  induction m generalizing t s with
  | zero => simp [oexec_zero]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, oexec_succ, ih, oexec_succ]
    congr 1; omega

lemma ostate_add (P : OracleProgram) (input : List ℝ) (t n : ℕ) :
    oracleState P V input ω (t + n) = oexec V ω P t (oracleState P V input ω t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, oracleState, ih, oexec_add, oexec_succ, oexec_zero]

def ostraight : OracleInstruction → Prop
  | .core j => straight j
  | _ => True

lemma ostepI_pc (ins : OracleInstruction) (h : ostraight ins) (t : ℕ) (s : OracleState A) :
    (ostepI V ω ins t s).machine.pc = s.machine.pc + 1 := by
  cases ins with
  | core j => exact stepI_pc j h _ t s.machine
  | sample dst src => simp only [ostepI]; split_ifs <;> rfl
  | evaluate dst src => rfl

def orun : List OracleInstruction → ℕ → OracleState A → OracleState A
  | [], _, s => s
  | i :: is, t, s => orun is (t + 1) (ostepI V ω i t s)

lemma orun_pc : ∀ (bl : List OracleInstruction) (t : ℕ) (s : OracleState A), (∀ ins ∈ bl, ostraight ins) →
    (orun V ω bl t s).machine.pc = s.machine.pc + bl.length := by
  intro bl
  induction bl with
  | nil => intro t s _; simp [orun]
  | cons i bl ih =>
    intro t s hb
    simp only [orun, List.length_cons]
    rw [ih (t + 1) _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)), ostepI_pc V ω i (hb i List.mem_cons_self)]
    omega

lemma oexec_block (P : OracleProgram) (a : ℕ) (is : List OracleInstruction)
    (hsub : (P.drop a).take is.length = is) (hstr : ∀ ins ∈ is, ostraight ins)
    (t : ℕ) (s : OracleState A) (hs : s.machine.pc = a) :
    oexec V ω P t s is.length = orun V ω is t s := by
  induction is generalizing a t s with
  | nil => rfl
  | cons i is ih =>
    have hP : P[a]? = some i := by
      have := congrArg (fun l => l[0]?) hsub
      simp only [List.getElem?_cons_zero] at this
      rw [List.getElem?_take, if_pos (by simp), List.getElem?_drop, Nat.add_zero] at this
      exact this
    rw [List.length_cons, oexec_succ, orun, ostep_eq V ω P t s i (hs ▸ hP)]
    apply ih (a + 1)
    · rw [List.length_cons] at hsub
      have key : ∀ (l : List OracleInstruction) (n : ℕ), l.take (n + 1) = i :: is → (l.drop 1).take n = is := by
        intro l n hl
        cases l with
        | nil => simp at hl
        | cons x xs => simp only [List.take_succ_cons, List.cons.injEq] at hl; simpa using hl.2
      have := key _ _ hsub
      rwa [List.drop_drop] at this
    · exact fun ins hins => hstr ins (List.mem_cons_of_mem _ hins)
    · rw [ostepI_pc V ω i (hstr i List.mem_cons_self), hs]

lemma get_single (P : OracleProgram) (A0 B : List OracleInstruction) (i : OracleInstruction)
    (hP : P = A0 ++ ([i] ++ B)) : P[A0.length]? = some i := by
  rw [hP, List.getElem?_append_right (by omega), Nat.sub_self]; rfl

lemma oblk (P : OracleProgram) (A0 is B : List OracleInstruction) (hP : P = A0 ++ (is ++ B))
    (hstr : ∀ ins ∈ is, ostraight ins) (m : ℕ) (hl : is.length = m) (t : ℕ) (s : OracleState A) (n : ℕ)
    (hs : s.machine.pc = A0.length) :
    oexec V ω P t s (m + n) = oexec V ω P (t + m) (orun V ω is t s) n := by
  subst hl
  rw [oexec_add, oexec_block V ω P A0.length is _ hstr t s hs]
  rw [hP, List.drop_left, List.take_left']; rfl

end Oracle

section Loop
variable {A : Type} {L : ℕ} (V : A → ℝ) (ω : ℕ → Fin L → A)

def withPc (s : OracleState A) (p : ℕ) (da : ℕ) : OracleState A :=
  ⟨⟨p, s.machine.R, s.machine.N⟩, s.points, s.samples, s.evaluations, s.arithmetic + da⟩

lemma ostep_nblt (P : OracleProgram) (t : ℕ) (s : OracleState A) (i j l : ℕ)
    (h : P[s.machine.pc]? = some (.core (.core (.nblt i j l)))) :
    oracleStep P V ω t s = if s.machine.N i < s.machine.N j then withPc s l 1 else withPc s (s.machine.pc + 1) 1 := by
  rw [ostep_eq V ω P t s _ h]
  simp only [ostepI, stepI, charge, withPc]
  split_ifs <;> rfl

lemma oloop (P : OracleProgram) (h ex c lim hb Tb : ℕ)
    (hhead : P[h]? = some (.core (.core (.nblt c lim (h + 2)))))
    (hjmp : P[h + 1]? = some (.core (.core (.nblt 3 2 ex))))
    (hback : P[hb]? = some (.core (.core (.nblt 3 2 h))))
    (Inv : ℕ → OracleState A → Prop) (n t0 : ℕ)
    (hI : ∀ i s, Inv i s → s.machine.pc = h ∧ s.machine.N 3 = 0 ∧ s.machine.N 2 = 1 ∧
      (s.machine.N c < s.machine.N lim ↔ i < n))
    (hbody : ∀ i s, i < n → Inv i s →
      (oexec V ω P (t0 + i * (Tb + 2) + 1) (withPc s (h + 2) 1) Tb).machine.pc = hb ∧
      (oexec V ω P (t0 + i * (Tb + 2) + 1) (withPc s (h + 2) 1) Tb).machine.N 3 = 0 ∧
      (oexec V ω P (t0 + i * (Tb + 2) + 1) (withPc s (h + 2) 1) Tb).machine.N 2 = 1 ∧
      Inv (i + 1) (withPc (oexec V ω P (t0 + i * (Tb + 2) + 1) (withPc s (h + 2) 1) Tb) h 1)) :
    ∀ s, Inv 0 s → ∃ sn, Inv n sn ∧ oexec V ω P t0 s (n * (Tb + 2) + 2) = withPc sn ex 2 := by
  have key : ∀ d j s, j + d = n → Inv j s →
      ∃ sn, Inv n sn ∧ oexec V ω P (t0 + j * (Tb + 2)) s (d * (Tb + 2) + 2) = withPc sn ex 2 := by
    intro d
    induction d with
    | zero =>
      intro j s hj hs
      obtain ⟨hpc, h3, h2, hlt⟩ := hI j s hs
      have hn : ¬ s.machine.N c < s.machine.N lim := by rw [hlt]; omega
      refine ⟨s, by rw [← show j = n by omega]; exact hs, ?_⟩
      rw [zero_mul, zero_add, oexec_two, ostep_nblt V ω P _ s c lim (h + 2) (hpc ▸ hhead), if_neg hn]
      have hp : (withPc s (s.machine.pc + 1) 1).machine.pc = h + 1 := by simp [withPc, hpc]
      rw [ostep_nblt V ω P _ _ 3 2 ex (hp ▸ hjmp), if_pos (by simp [withPc, h3, h2])]
      simp [withPc]
    | succ d ih =>
      intro j s hj hs
      obtain ⟨hpc, h3, h2, hlt⟩ := hI j s hs
      have hgo : s.machine.N c < s.machine.N lim := by rw [hlt]; omega
      obtain ⟨hpcb, hb3, hb2, hinv⟩ := hbody j s (by omega) hs
      set s' := oexec V ω P (t0 + j * (Tb + 2) + 1) (withPc s (h + 2) 1) Tb with hs'
      have e1 : oexec V ω P (t0 + j * (Tb + 2)) s (Tb + 2) = withPc s' h 1 := by
        have : oexec V ω P (t0 + j * (Tb + 2)) s (1 + (Tb + 1)) = withPc s' h 1 := by
          rw [oexec_add, oexec_one, ostep_nblt V ω P _ s c lim (h + 2) (hpc ▸ hhead), if_pos hgo, oexec_add,
            ← hs', oexec_one, ostep_nblt V ω P _ s' 3 2 h (hpcb ▸ hback), if_pos (by rw [hb3, hb2]; omega)]
        rwa [show 1 + (Tb + 1) = Tb + 2 by omega] at this
      obtain ⟨sn, hsn, he⟩ := ih (j + 1) (withPc s' h 1) (by omega) hinv
      refine ⟨sn, hsn, ?_⟩
      rw [show (d + 1) * (Tb + 2) + 2 = (Tb + 2) + (d * (Tb + 2) + 2) by ring, oexec_add, e1,
        show t0 + j * (Tb + 2) + (Tb + 2) = t0 + (j + 1) * (Tb + 2) by ring, he]
  intro s hs
  have := key n 0 s (by omega) hs
  simpa using this

end Loop

set_option maxRecDepth 8000
-- generated by gen/prog16.py
def b_init0 : OracleProgram := [.core (.toIndex 0 0),
  .core (.core (.nconst 2 1)),
  .core (.core (.nconst 12 100)),
  .core (.core (.rconst 10 16)),
  .core (.core (.rconst 11 2)),
  .core (.exp 11 11),
  .core (.core (.rmul 10 10 11)),
  .core (.core (.rmul 10 10 0)),
  .core (.core (.rmul 11 1 1)),
  .core (.core (.rdiv 10 10 11)),
  .core (.core (.rconst 11 0)),
  .core (.core (.rsub 10 11 10)),
  .core (.truncate 10 10),
  .core (.core (.rsub 10 11 10)),
  .core (.toIndex 1 10),
  .core (.core (.rconst 10 1)),
  .core (.core (.rdiv 10 10 2)),
  .core (.log 10 10),
  .core (.core (.rconst 11 16)),
  .core (.core (.rmul 10 11 10)),
  .core (.core (.rconst 11 0)),
  .core (.core (.rsub 10 11 10)),
  .core (.truncate 10 10),
  .core (.core (.rsub 10 11 10)),
  .core (.toIndex 14 10),
  .core (.core (.nadd 4 14 14)),
  .core (.core (.nadd 4 4 2)),
  .core (.core (.nadd 6 14 2)),
  .core (.core (.rconst 10 10)),
  .core (.core (.rmul 10 10 0)),
  .core (.core (.rdiv 10 10 1)),
  .core (.toIndex 5 10),
  .core (.core (.nadd 5 5 2)),
  .core (.core (.rconst 11 5)),
  .core (.core (.rdiv 6 1 11)),
  .core (.core (.rconst 10 1)),
  .core (.core (.rdiv 4 10 0)),
  .core (.fromIndex 5 1),
  .core (.fromIndex 14 6),
  .core (.core (.nconst 7 0))]
def b_rHead0 : OracleProgram := [.core (.core (.nblt 7 4 42))]
def b_rHead1 : OracleProgram := [.core (.core (.nblt 3 2 72))]
def b_rPre0 : OracleProgram := [.core (.core (.rconst 7 1)),
  .core (.core (.nconst 8 0))]
def b_sHead0 : OracleProgram := [.core (.core (.nblt 8 0 46))]
def b_sHead1 : OracleProgram := [.core (.core (.nblt 3 2 61))]
def b_sPre0 : OracleProgram := [.core (.core (.rconst 8 0)),
  .core (.core (.nconst 9 0))]
def b_mHead0 : OracleProgram := [.core (.core (.nblt 9 1 50))]
def b_mHead1 : OracleProgram := [.core (.core (.nblt 3 2 57))]
def b_mBody0 : OracleProgram := [.sample 0 8,
  .evaluate 9 0,
  .core (.core (.rmul 9 9 4)),
  .core (.exp 9 9),
  .core (.core (.radd 8 8 9)),
  .core (.core (.nadd 9 9 2))]
def b_mJmp0 : OracleProgram := [.core (.core (.nblt 3 2 48))]
def b_sPost0 : OracleProgram := [.core (.core (.rdiv 8 8 5)),
  .core (.core (.rmul 7 7 8)),
  .core (.core (.nadd 8 8 2))]
def b_sJmp0 : OracleProgram := [.core (.core (.nblt 3 2 44))]
def b_rPost0 : OracleProgram := [.core (.log 10 7),
  .core (.core (.radd 10 10 0)),
  .core (.core (.rdiv 10 10 6)),
  .core (.toIndex 10 10),
  .core (.core (.nadd 11 12 10)),
  .core (.core (.rload 17 11)),
  .core (.core (.rconst 18 1)),
  .core (.core (.radd 17 17 18)),
  .core (.core (.rstore 11 17)),
  .core (.core (.nadd 7 7 2))]
def b_rJmp0 : OracleProgram := [.core (.core (.nblt 3 2 40))]
def b_cPre0 : OracleProgram := [.core (.core (.nconst 13 0))]
def b_cHead0 : OracleProgram := [.core (.core (.nblt 13 5 75))]
def b_cHead1 : OracleProgram := [.core (.core (.nblt 3 2 85))]
def b_cBody0 : OracleProgram := [.core (.core (.nadd 11 12 13)),
  .core (.core (.rload 17 11)),
  .core (.core (.radd 19 19 17)),
  .core (.core (.rdiv 18 19 14)),
  .core (.truncate 18 18),
  .core (.core (.rconst 20 1)),
  .core (.core (.rsub 18 20 18)),
  .core (.core (.radd 16 16 18)),
  .core (.core (.nadd 13 13 2))]
def b_cJmp0 : OracleProgram := [.core (.core (.nblt 3 2 73))]
def b_fin0 : OracleProgram := [.core (.core (.rmul 10 6 16)),
  .core (.core (.rsub 10 10 0)),
  .core (.exp 3 10)]
def b_halt0 : OracleProgram := [.core (.core .halt)]
def prog : OracleProgram := b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0
lemma len_init0 : b_init0.length = 40 := rfl
lemma len_rHead0 : b_rHead0.length = 1 := rfl
lemma len_rHead1 : b_rHead1.length = 1 := rfl
lemma len_rPre0 : b_rPre0.length = 2 := rfl
lemma len_sHead0 : b_sHead0.length = 1 := rfl
lemma len_sHead1 : b_sHead1.length = 1 := rfl
lemma len_sPre0 : b_sPre0.length = 2 := rfl
lemma len_mHead0 : b_mHead0.length = 1 := rfl
lemma len_mHead1 : b_mHead1.length = 1 := rfl
lemma len_mBody0 : b_mBody0.length = 6 := rfl
lemma len_mJmp0 : b_mJmp0.length = 1 := rfl
lemma len_sPost0 : b_sPost0.length = 3 := rfl
lemma len_sJmp0 : b_sJmp0.length = 1 := rfl
lemma len_rPost0 : b_rPost0.length = 10 := rfl
lemma len_rJmp0 : b_rJmp0.length = 1 := rfl
lemma len_cPre0 : b_cPre0.length = 1 := rfl
lemma len_cHead0 : b_cHead0.length = 1 := rfl
lemma len_cHead1 : b_cHead1.length = 1 := rfl
lemma len_cBody0 : b_cBody0.length = 9 := rfl
lemma len_cJmp0 : b_cJmp0.length = 1 := rfl
lemma len_fin0 : b_fin0.length = 3 := rfl
lemma len_halt0 : b_halt0.length = 1 := rfl
lemma split_init0 : prog = ([]) ++ (b_init0 ++ (b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_init0 : ([] : OracleProgram).length = 0 := rfl
lemma split_rHead0 : prog = (b_init0) ++ (b_rHead0 ++ (b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_rHead0 : (b_init0).length = 40 := by
  simp only [List.length_append, len_init0]
lemma split_rHead1 : prog = (b_init0 ++ b_rHead0) ++ (b_rHead1 ++ (b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_rHead1 : (b_init0 ++ b_rHead0).length = 41 := by
  simp only [List.length_append, len_init0, len_rHead0]
lemma split_rPre0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1) ++ (b_rPre0 ++ (b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_rPre0 : (b_init0 ++ b_rHead0 ++ b_rHead1).length = 42 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1]
lemma split_sHead0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0) ++ (b_sHead0 ++ (b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sHead0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0).length = 44 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0]
lemma split_sHead1 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0) ++ (b_sHead1 ++ (b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sHead1 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0).length = 45 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0]
lemma split_sPre0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1) ++ (b_sPre0 ++ (b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sPre0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1).length = 46 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1]
lemma split_mHead0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0) ++ (b_mHead0 ++ (b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_mHead0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0).length = 48 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0]
lemma split_mHead1 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0) ++ (b_mHead1 ++ (b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_mHead1 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0).length = 49 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0]
lemma split_mBody0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1) ++ (b_mBody0 ++ (b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_mBody0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1).length = 50 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1]
lemma split_mJmp0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0) ++ (b_mJmp0 ++ (b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_mJmp0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0).length = 56 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0]
lemma split_sPost0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0) ++ (b_sPost0 ++ (b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sPost0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0).length = 57 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0]
lemma split_sJmp0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0) ++ (b_sJmp0 ++ (b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_sJmp0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0).length = 60 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0]
lemma split_rPost0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0) ++ (b_rPost0 ++ (b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_rPost0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0).length = 61 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0]
lemma split_rJmp0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0) ++ (b_rJmp0 ++ (b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_rJmp0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0).length = 71 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0]
lemma split_cPre0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0) ++ (b_cPre0 ++ (b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_cPre0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0).length = 72 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0]
lemma split_cHead0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0) ++ (b_cHead0 ++ (b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_cHead0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0).length = 73 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0, len_cPre0]
lemma split_cHead1 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0) ++ (b_cHead1 ++ (b_cBody0 ++ b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_cHead1 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0).length = 74 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0, len_cPre0, len_cHead0]
lemma split_cBody0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1) ++ (b_cBody0 ++ (b_cJmp0 ++ b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_cBody0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1).length = 75 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0, len_cPre0, len_cHead0, len_cHead1]
lemma split_cJmp0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0) ++ (b_cJmp0 ++ (b_fin0 ++ b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_cJmp0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0).length = 84 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0, len_cPre0, len_cHead0, len_cHead1, len_cBody0]
lemma split_fin0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0) ++ (b_fin0 ++ (b_halt0)) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_fin0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0).length = 85 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0, len_cPre0, len_cHead0, len_cHead1, len_cBody0, len_cJmp0]
lemma split_halt0 : prog = (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0) ++ (b_halt0 ++ ([])) := by
  unfold prog; simp only [List.append_assoc, List.nil_append, List.append_nil]
lemma prelen_halt0 : (b_init0 ++ b_rHead0 ++ b_rHead1 ++ b_rPre0 ++ b_sHead0 ++ b_sHead1 ++ b_sPre0 ++ b_mHead0 ++ b_mHead1 ++ b_mBody0 ++ b_mJmp0 ++ b_sPost0 ++ b_sJmp0 ++ b_rPost0 ++ b_rJmp0 ++ b_cPre0 ++ b_cHead0 ++ b_cHead1 ++ b_cBody0 ++ b_cJmp0 ++ b_fin0).length = 88 := by
  simp only [List.length_append, len_init0, len_rHead0, len_rHead1, len_rPre0, len_sHead0, len_sHead1, len_sPre0, len_mHead0, len_mHead1, len_mBody0, len_mJmp0, len_sPost0, len_sJmp0, len_rPost0, len_rJmp0, len_cPre0, len_cHead0, len_cHead1, len_cBody0, len_cJmp0, len_fin0]
lemma str_init0 : ∀ ins ∈ b_init0, ostraight ins := by
  simp only [b_init0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_rHead0 : prog[40]? = some (.core (.core (.nblt 7 4 42))) := by
  have := get_single prog _ _ _ split_rHead0; rwa [prelen_rHead0] at this
lemma get_rHead1 : prog[41]? = some (.core (.core (.nblt 3 2 72))) := by
  have := get_single prog _ _ _ split_rHead1; rwa [prelen_rHead1] at this
lemma str_rPre0 : ∀ ins ∈ b_rPre0, ostraight ins := by
  simp only [b_rPre0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_sHead0 : prog[44]? = some (.core (.core (.nblt 8 0 46))) := by
  have := get_single prog _ _ _ split_sHead0; rwa [prelen_sHead0] at this
lemma get_sHead1 : prog[45]? = some (.core (.core (.nblt 3 2 61))) := by
  have := get_single prog _ _ _ split_sHead1; rwa [prelen_sHead1] at this
lemma str_sPre0 : ∀ ins ∈ b_sPre0, ostraight ins := by
  simp only [b_sPre0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_mHead0 : prog[48]? = some (.core (.core (.nblt 9 1 50))) := by
  have := get_single prog _ _ _ split_mHead0; rwa [prelen_mHead0] at this
lemma get_mHead1 : prog[49]? = some (.core (.core (.nblt 3 2 57))) := by
  have := get_single prog _ _ _ split_mHead1; rwa [prelen_mHead1] at this
lemma str_mBody0 : ∀ ins ∈ b_mBody0, ostraight ins := by
  simp only [b_mBody0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_mJmp0 : prog[56]? = some (.core (.core (.nblt 3 2 48))) := by
  have := get_single prog _ _ _ split_mJmp0; rwa [prelen_mJmp0] at this
lemma str_sPost0 : ∀ ins ∈ b_sPost0, ostraight ins := by
  simp only [b_sPost0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_sJmp0 : prog[60]? = some (.core (.core (.nblt 3 2 44))) := by
  have := get_single prog _ _ _ split_sJmp0; rwa [prelen_sJmp0] at this
lemma str_rPost0 : ∀ ins ∈ b_rPost0, ostraight ins := by
  simp only [b_rPost0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_rJmp0 : prog[71]? = some (.core (.core (.nblt 3 2 40))) := by
  have := get_single prog _ _ _ split_rJmp0; rwa [prelen_rJmp0] at this
lemma str_cPre0 : ∀ ins ∈ b_cPre0, ostraight ins := by
  simp only [b_cPre0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_cHead0 : prog[73]? = some (.core (.core (.nblt 13 5 75))) := by
  have := get_single prog _ _ _ split_cHead0; rwa [prelen_cHead0] at this
lemma get_cHead1 : prog[74]? = some (.core (.core (.nblt 3 2 85))) := by
  have := get_single prog _ _ _ split_cHead1; rwa [prelen_cHead1] at this
lemma str_cBody0 : ∀ ins ∈ b_cBody0, ostraight ins := by
  simp only [b_cBody0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_cJmp0 : prog[84]? = some (.core (.core (.nblt 3 2 73))) := by
  have := get_single prog _ _ _ split_cJmp0; rwa [prelen_cJmp0] at this
lemma str_fin0 : ∀ ins ∈ b_fin0, ostraight ins := by
  simp only [b_fin0, List.forall_mem_cons, ostraight, straight, and_true, true_and, implies_true, and_self]
  try (intro x hx; cases hx)
lemma get_halt0 : prog[88]? = some (.core (.core .halt)) := by
  have := get_single prog _ _ _ split_halt0; rwa [prelen_halt0] at this

section Init
variable {A : Type} {L : ℕ} (V : A → ℝ) (ω : ℕ → Fin L → A)

lemma ceil_trick (x : ℝ) (hx : 0 ≤ x) : ⌊(0:ℝ) - ((Int.floor ((0:ℝ) - x) : ℤ) : ℝ)⌋₊ = ⌈x⌉₊ := by
  rw [show (0:ℝ) - x = -x from zero_sub x, Int.floor_neg, Int.cast_neg, zero_sub, neg_neg,
    ← Int.natCast_ceil_eq_ceil hx, Int.cast_natCast, Nat.floor_natCast]

def cV (δ : ℝ) : ℕ := ⌈16 * Real.log (1 / δ)⌉₊
def NBV (L : ℕ) (ε : ℝ) : ℕ := ⌊10 * (L : ℝ) / ε⌋₊ + 1

/-- facts holding throughout the main loops -/
structure CF (L : ℕ) (ε δ : ℝ) (s : OracleState A) : Prop where
  n0 : s.machine.N 0 = L
  n1 : s.machine.N 1 = productSamples L ε
  n2 : s.machine.N 2 = 1
  n3 : s.machine.N 3 = 0
  n4 : s.machine.N 4 = medianRepeats δ
  n5 : s.machine.N 5 = NBV L ε
  n6 : s.machine.N 6 = cV δ + 1
  n12 : s.machine.N 12 = 100
  r0 : s.machine.R 0 = L
  r4 : s.machine.R 4 = 1 / L
  r5 : s.machine.R 5 = (productSamples L ε : ℝ)
  r6 : s.machine.R 6 = ε / 5
  r14 : s.machine.R 14 = ((cV δ + 1 : ℕ) : ℝ)

set_option maxHeartbeats 4000000 in
lemma init_eff (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1) :
    let s := orun V ω b_init0 0 (oracleState prog V [(L : ℝ), ε, δ] ω 0)
    s.machine.pc = 40 ∧ CF L ε δ s ∧ s.machine.N 7 = 0 ∧ s.machine.R 16 = 0 ∧ s.machine.R 19 = 0 ∧
      (∀ b, s.machine.R (100 + b) = 0) ∧ s.samples = 0 ∧ s.evaluations = 0 ∧ s.arithmetic = 40 := by
  intro s
  have hR : ∀ b, (MatMulTimeLP.initState [(L : ℝ), ε, δ]).R (100 + b) = 0 := by
    intro b; show List.getD _ _ _ = _
    rw [List.getD_eq_default _ _ (by simp; omega)]
  have i0 : (MatMulTimeLP.initState [(L : ℝ), ε, δ]).R 0 = L := rfl
  have i1 : (MatMulTimeLP.initState [(L : ℝ), ε, δ]).R 1 = ε := rfl
  have i2 : (MatMulTimeLP.initState [(L : ℝ), ε, δ]).R 2 = δ := rfl
  have i16 : (MatMulTimeLP.initState [(L : ℝ), ε, δ]).R 16 = 0 := rfl
  have i19 : (MatMulTimeLP.initState [(L : ℝ), ε, δ]).R 19 = 0 := rfl
  have iN : ∀ i, (MatMulTimeLP.initState [(L : ℝ), ε, δ]).N i = 0 := fun _ => rfl
  have ipc : (MatMulTimeLP.initState [(L : ℝ), ε, δ]).pc = 0 := rfl
  have hm : ⌊(0:ℝ) - ((Int.floor ((0:ℝ) - 16 * Real.exp 2 * (L : ℝ) / (ε * ε)) : ℤ) : ℝ)⌋₊ = productSamples L ε := by
    rw [ceil_trick _ (by positivity)]; unfold productSamples; rw [sq]
  have hc0 : 0 ≤ 16 * Real.log (1 / δ) := by
    have : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith)
    linarith
  have hc : ⌊(0:ℝ) - ((Int.floor ((0:ℝ) - 16 * Real.log (1 / δ)) : ℤ) : ℝ)⌋₊ = cV δ := by
    rw [ceil_trick _ hc0]; rfl
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) only [s, b_init0, orun, ostepI, stepI, charge, oracleState,
    Function.update_apply, ite_true, ite_false, i0, i1, i2, i16, i19, iN, ipc, hm, hc]
  all_goals try rfl
  · exact Nat.floor_natCast L
  · unfold medianRepeats cV; omega
  · intro b
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    exact hR b

end Init

end TFIMPhaseDiagram.Classical.P16P


-- ===== Solutions/P16M.lean =====

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.P16P
open MatMulTimeLP TFIMPhaseDiagram.Classical

section Loops
variable {A : Type} {L : ℕ} (V : A → ℝ) (ω : ℕ → Fin L → A)

def fv (hL : 0 < L) (t i : ℕ) : ℝ := Real.exp (V (ω t ⟨i % L, Nat.mod_lt _ hL⟩) * (1 / (L : ℝ)))

lemma body_run (P : OracleProgram) (A0 is B : List OracleInstruction) (hP : P = A0 ++ (is ++ B))
    (hstr : ∀ ins ∈ is, ostraight ins) (m : ℕ) (hl : is.length = m) (t : ℕ) (s : OracleState A)
    (hs : s.machine.pc = A0.length) : oexec V ω P t s m = orun V ω is t s := by
  have := oblk V ω P A0 is B hP hstr m hl t s 0 hs
  simpa [oexec_zero] using this

set_option maxHeartbeats 1000000 in
lemma mloop (hL : 0 < L) (m t0 : ℕ) (s0 : OracleState A) (hpc : s0.machine.pc = 48)
    (h1 : s0.machine.N 1 = m) (h2 : s0.machine.N 2 = 1) (h3 : s0.machine.N 3 = 0)
    (h8 : s0.machine.N 8 < L) (h9 : s0.machine.N 9 = 0) (hR8 : s0.machine.R 8 = 0)
    (hR4 : s0.machine.R 4 = 1 / (L : ℝ)) :
    ∃ sn : OracleState A, oexec V ω prog t0 s0 (m * (6 + 2) + 2) = withPc sn 57 2 ∧
      (∀ k, k ≠ 8 → k ≠ 9 → sn.machine.R k = s0.machine.R k) ∧
      (∀ k, k ≠ 9 → sn.machine.N k = s0.machine.N k) ∧
      sn.machine.R 8 = ∑ j ∈ Finset.range m, fv V ω hL (t0 + j * (6 + 2) + 1) (s0.machine.N 8) ∧
      sn.samples = s0.samples + m ∧ sn.evaluations = s0.evaluations + m := by
  let Inv : ℕ → OracleState A → Prop := fun j s =>
    s.machine.pc = 48 ∧ s.machine.N 9 = j ∧
    (∀ k, k ≠ 8 → k ≠ 9 → s.machine.R k = s0.machine.R k) ∧
    (∀ k, k ≠ 9 → s.machine.N k = s0.machine.N k) ∧
    s.machine.R 8 = ∑ j' ∈ Finset.range j, fv V ω hL (t0 + j' * (6 + 2) + 1) (s0.machine.N 8) ∧
    s.samples = s0.samples + j ∧ s.evaluations = s0.evaluations + j
  have hloop := oloop V ω prog 48 57 9 1 56 6 get_mHead0 get_mHead1 get_mJmp0 Inv m t0 ?_ ?_ s0
    ⟨hpc, h9, fun _ _ _ => rfl, fun _ _ => rfl, by simp [hR8], by simp, by simp⟩
  · obtain ⟨sn, ⟨_, _, hR, hN, hR8', hs, he⟩, heq⟩ := hloop
    exact ⟨sn, heq, hR, hN, hR8', hs, he⟩
  · rintro i s ⟨hp, h9', _, hN, _⟩
    refine ⟨hp, by rw [hN 3 (by decide), h3], by rw [hN 2 (by decide), h2], ?_⟩
    rw [h9', hN 1 (by decide), h1]
  · rintro j s hj ⟨hp, h9', hR, hN, hR8', hs, he⟩
    have hs8 : s.machine.N 8 < L := by rw [hN 8 (by decide)]; exact h8
    have hω : ∀ t, ω t ⟨s.machine.N 8, hs8⟩ = ω t ⟨s0.machine.N 8 % L, Nat.mod_lt _ hL⟩ := by
      intro t; congr 1; ext; simp only [hN 8 (by decide), Nat.mod_eq_of_lt h8]
    have hs4 : s.machine.R 4 = 1 / (L : ℝ) := by rw [hR 4 (by decide) (by decide), hR4]
    rw [body_run V ω prog _ _ _ split_mBody0 str_mBody0 6 len_mBody0 _ _ (by rw [prelen_mBody0]; rfl)]
    have hs2 : s.machine.N 2 = 1 := by rw [hN 2 (by decide), h2]
    have hs3 : s.machine.N 3 = 0 := by rw [hN 3 (by decide), h3]
    simp (config := {decide := true}) only [Inv, b_mBody0, orun, ostepI, stepI, charge, withPc, dif_pos hs8,
      Function.update_apply, Function.update_self, ite_true, ite_false, hs4, h9', hω, hs2, hs3]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk8 hk9; rw [if_neg hk8, if_neg hk9, if_neg hk9, if_neg hk9, hR k hk8 hk9]
    · intro k hk9; rw [if_neg hk9, hN k hk9]
    · rw [hR8', Finset.sum_range_succ]; rfl
    · rw [hs]; ring
    · rw [he]; ring

def Ts (m : ℕ) : ℕ := 2 + (m * (6 + 2) + 2) + 3

def ssum (hL : 0 < L) (m t i : ℕ) : ℝ := ∑ j ∈ Finset.range m, fv V ω hL (t + j * (6 + 2) + 1) i

set_option maxHeartbeats 1000000 in
lemma sloop (hL : 0 < L) (m t0 : ℕ) (s0 : OracleState A) (hpc : s0.machine.pc = 44)
    (h0 : s0.machine.N 0 = L) (h1 : s0.machine.N 1 = m) (h2 : s0.machine.N 2 = 1) (h3 : s0.machine.N 3 = 0)
    (h8 : s0.machine.N 8 = 0) (hR7 : s0.machine.R 7 = 1)
    (hR4 : s0.machine.R 4 = 1 / (L : ℝ)) (hR5 : s0.machine.R 5 = m) :
    ∃ sn : OracleState A, oexec V ω prog t0 s0 (L * (Ts m + 2) + 2) = withPc sn 61 2 ∧
      (∀ k, k ≠ 7 → k ≠ 8 → k ≠ 9 → sn.machine.R k = s0.machine.R k) ∧
      (∀ k, k ≠ 8 → k ≠ 9 → sn.machine.N k = s0.machine.N k) ∧
      sn.machine.R 7 = ∏ i ∈ Finset.range L, (ssum V ω hL m (t0 + i * (Ts m + 2) + 1 + 2) i / m) ∧
      sn.samples = s0.samples + L * m ∧ sn.evaluations = s0.evaluations + L * m := by
  let Inv : ℕ → OracleState A → Prop := fun i s =>
    s.machine.pc = 44 ∧ s.machine.N 8 = i ∧
    (∀ k, k ≠ 7 → k ≠ 8 → k ≠ 9 → s.machine.R k = s0.machine.R k) ∧
    (∀ k, k ≠ 8 → k ≠ 9 → s.machine.N k = s0.machine.N k) ∧
    s.machine.R 7 = ∏ i' ∈ Finset.range i, (ssum V ω hL m (t0 + i' * (Ts m + 2) + 1 + 2) i' / m) ∧
    s.samples = s0.samples + i * m ∧ s.evaluations = s0.evaluations + i * m
  have hloop := oloop V ω prog 44 61 8 0 60 (Ts m) get_sHead0 get_sHead1 get_sJmp0 Inv L t0 ?_ ?_ s0
    ⟨hpc, h8, fun _ _ _ _ => rfl, fun _ _ _ => rfl, by simp [hR7], by simp, by simp⟩
  · obtain ⟨sn, ⟨_, _, hR, hN, hR7', hs, he⟩, heq⟩ := hloop
    exact ⟨sn, heq, hR, hN, hR7', hs, he⟩
  · rintro i s ⟨hp, h8', _, hN, _⟩
    refine ⟨hp, by rw [hN 3 (by decide) (by decide), h3], by rw [hN 2 (by decide) (by decide), h2], ?_⟩
    rw [h8', hN 0 (by decide) (by decide), h0]
  · rintro i s hi ⟨hp, h8', hR, hN, hR7', hs, he⟩
    set t1 := t0 + i * (Ts m + 2) + 1 with ht1
    set s1 := orun V ω b_sPre0 t1 (withPc s (44 + 2) 1) with hs1
    have E1 : oexec V ω prog t1 (withPc s (44 + 2) 1) (Ts m) =
        oexec V ω prog (t1 + 2) s1 ((m * (6 + 2) + 2) + 3) := by
      unfold Ts; rw [show 2 + (m * (6 + 2) + 2) + 3 = 2 + ((m * (6 + 2) + 2) + 3) by ring]
      exact oblk V ω prog _ _ _ split_sPre0 str_sPre0 2 len_sPre0 _ _ _ (by rw [prelen_sPre0]; rfl)
    have hs2 : s.machine.N 2 = 1 := by rw [hN 2 (by decide) (by decide), h2]
    have hs3 : s.machine.N 3 = 0 := by rw [hN 3 (by decide) (by decide), h3]
    have f1 : s1.machine.pc = 48 ∧ s1.machine.N 1 = m ∧ s1.machine.N 2 = 1 ∧ s1.machine.N 3 = 0 ∧
        s1.machine.N 8 = i ∧ s1.machine.N 9 = 0 ∧ s1.machine.R 8 = 0 ∧ s1.machine.R 4 = 1 / (L : ℝ) ∧
        (∀ k, k ≠ 8 → s1.machine.R k = s.machine.R k) ∧ (∀ k, k ≠ 9 → s1.machine.N k = s.machine.N k) ∧
        s1.samples = s.samples ∧ s1.evaluations = s.evaluations := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp (config := {decide := true}) only [hs1, b_sPre0, orun, ostepI, stepI, charge, withPc,
        Function.update_apply, ite_true, ite_false, hs2, hs3, h8']
      all_goals try rfl
      · rw [hN 1 (by decide) (by decide), h1]
      · rw [hR 4 (by decide) (by decide) (by decide), hR4]
      · intro k hk; rw [if_neg hk]
      · intro k hk; rw [if_neg hk]
    obtain ⟨p1, n1, n2, n3, n8, n9, r8, r4, fR, fN, fs, fe⟩ := f1
    obtain ⟨sn, hE, hRn, hNn, hR8n, hsn, hen⟩ := mloop V ω hL m (t1 + 2) s1 p1 n1 n2 n3 (by rw [n8]; exact hi) n9 r8 r4
    have E2 : oexec V ω prog (t1 + 2) s1 ((m * (6 + 2) + 2) + 3) =
        orun V ω b_sPost0 (t1 + 2 + (m * (6 + 2) + 2)) (withPc sn 57 2) := by
      rw [oexec_add, hE]
      exact body_run V ω prog _ _ _ split_sPost0 str_sPost0 3 len_sPost0 _ _ (by rw [prelen_sPost0]; rfl)
    rw [E1, E2]
    have q2 : sn.machine.N 2 = 1 := by rw [hNn 2 (by decide), n2]
    have q3 : sn.machine.N 3 = 0 := by rw [hNn 3 (by decide), n3]
    have q8 : sn.machine.N 8 = i := by rw [hNn 8 (by decide), n8]
    have q5 : sn.machine.R 5 = m := by
      rw [hRn 5 (by decide) (by decide), fR 5 (by decide), hR 5 (by decide) (by decide) (by decide), hR5]
    have q7 : sn.machine.R 7 = s.machine.R 7 := by rw [hRn 7 (by decide) (by decide), fR 7 (by decide)]
    simp (config := {decide := true}) only [Inv, b_sPost0, orun, ostepI, stepI, charge, withPc,
      Function.update_apply, ite_true, ite_false, q2, q3, q8, q5, q7]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk7 hk8 hk9
      rw [if_neg hk7, if_neg hk8, hRn k hk8 hk9, fR k hk8, hR k hk7 hk8 hk9]
    · intro k hk8 hk9
      rw [if_neg hk8, hNn k hk9, fN k hk9, hN k hk8 hk9]
    · rw [hR7', Finset.prod_range_succ, hR8n, n8]; rfl
    · rw [hsn, fs, hs]; ring
    · rw [hen, fe, he]; ring

def Tr (L m : ℕ) : ℕ := 2 + (L * (Ts m + 2) + 2) + 10

def Yv (hL : 0 < L) (m t0 ρ : ℕ) : ℝ :=
  ∏ i ∈ Finset.range L, (ssum V ω hL m (t0 + ρ * (Tr L m + 2) + 1 + 2 + i * (Ts m + 2) + 1 + 2) i / m)

def BkV (hL : 0 < L) (m t0 : ℕ) (a w : ℝ) (ρ : ℕ) : ℕ := ⌊(Real.log (Yv V ω hL m t0 ρ) + a) / w⌋₊

lemma cnt_succ (f : ℕ → ℕ) (ρ b : ℕ) :
    (((Finset.range (ρ + 1)).filter (fun x => f x = b)).card : ℝ) =
      (((Finset.range ρ).filter (fun x => f x = b)).card : ℝ) + (if f ρ = b then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
  · simp

set_option maxHeartbeats 2000000 in
lemma rloop (hL : 0 < L) (m r t0 : ℕ) (s0 : OracleState A) (hpc : s0.machine.pc = 40)
    (h0 : s0.machine.N 0 = L) (h1 : s0.machine.N 1 = m) (h2 : s0.machine.N 2 = 1) (h3 : s0.machine.N 3 = 0)
    (h4 : s0.machine.N 4 = r) (h7 : s0.machine.N 7 = 0) (h12 : s0.machine.N 12 = 100)
    (hR4 : s0.machine.R 4 = 1 / (L : ℝ)) (hR5 : s0.machine.R 5 = m) (hmem : ∀ b, s0.machine.R (100 + b) = 0) :
    ∃ sn : OracleState A, oexec V ω prog t0 s0 (r * (Tr L m + 2) + 2) = withPc sn 72 2 ∧
      (∀ k, k < 100 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → k ≠ 18 → sn.machine.R k = s0.machine.R k) ∧
      (∀ k, k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → sn.machine.N k = s0.machine.N k) ∧
      (∀ b, sn.machine.R (100 + b) =
        (((Finset.range r).filter (fun x => BkV V ω hL m t0 (s0.machine.R 0) (s0.machine.R 6) x = b)).card : ℝ)) ∧
      sn.samples = s0.samples + r * (L * m) ∧ sn.evaluations = s0.evaluations + r * (L * m) := by
  let Inv : ℕ → OracleState A → Prop := fun ρ s =>
    s.machine.pc = 40 ∧ s.machine.N 7 = ρ ∧
    (∀ k, k < 100 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → k ≠ 18 → s.machine.R k = s0.machine.R k) ∧
    (∀ k, k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → s.machine.N k = s0.machine.N k) ∧
    (∀ b, s.machine.R (100 + b) =
        (((Finset.range ρ).filter (fun x => BkV V ω hL m t0 (s0.machine.R 0) (s0.machine.R 6) x = b)).card : ℝ)) ∧
    s.samples = s0.samples + ρ * (L * m) ∧ s.evaluations = s0.evaluations + ρ * (L * m)
  have hloop := oloop V ω prog 40 72 7 4 71 (Tr L m) get_rHead0 get_rHead1 get_rJmp0 Inv r t0 ?_ ?_ s0
    ⟨hpc, h7, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, by simp [hmem], by simp, by simp⟩
  · obtain ⟨sn, ⟨_, _, hR, hN, hM, hs, he⟩, heq⟩ := hloop
    exact ⟨sn, heq, hR, hN, hM, hs, he⟩
  · rintro i s ⟨hp, h7', _, hN, _⟩
    refine ⟨hp, by rw [hN 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3],
      by rw [hN 2 (by decide) (by decide) (by decide) (by decide) (by decide), h2], ?_⟩
    rw [h7', hN 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
  · rintro ρ s hρ ⟨hp, h7', hR, hN, hM, hs, he⟩
    set t1 := t0 + ρ * (Tr L m + 2) + 1 with ht1
    set s1 := orun V ω b_rPre0 t1 (withPc s (40 + 2) 1) with hs1
    have E1 : oexec V ω prog t1 (withPc s (40 + 2) 1) (Tr L m) =
        oexec V ω prog (t1 + 2) s1 ((L * (Ts m + 2) + 2) + 10) := by
      unfold Tr; rw [show 2 + (L * (Ts m + 2) + 2) + 10 = 2 + ((L * (Ts m + 2) + 2) + 10) by ring]
      exact oblk V ω prog _ _ _ split_rPre0 str_rPre0 2 len_rPre0 _ _ _ (by rw [prelen_rPre0]; rfl)
    have nN : ∀ k, k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → s.machine.N k = s0.machine.N k := hN
    have f1 : s1.machine.pc = 44 ∧ s1.machine.N 0 = L ∧ s1.machine.N 1 = m ∧ s1.machine.N 2 = 1 ∧
        s1.machine.N 3 = 0 ∧ s1.machine.N 8 = 0 ∧ s1.machine.R 7 = 1 ∧ s1.machine.R 4 = 1 / (L : ℝ) ∧
        s1.machine.R 5 = m ∧
        (∀ k, k ≠ 7 → s1.machine.R k = s.machine.R k) ∧ (∀ k, k ≠ 8 → s1.machine.N k = s.machine.N k) ∧
        s1.samples = s.samples ∧ s1.evaluations = s.evaluations := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals simp (config := {decide := true}) only [hs1, b_rPre0, orun, ostepI, stepI, charge, withPc,
        Function.update_apply, ite_true, ite_false]
      all_goals try rfl
      · rw [nN 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0]
      · rw [nN 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1]
      · rw [nN 2 (by decide) (by decide) (by decide) (by decide) (by decide), h2]
      · rw [nN 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]
      · rw [hR 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR4]
      · rw [hR 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hR5]
      · intro k hk; rw [if_neg hk]
      · intro k hk; rw [if_neg hk]
    obtain ⟨p1, n0, n1, n2, n3, n8, r7, r4, r5, fR, fN, fs, fe⟩ := f1
    obtain ⟨sn, hE, hRn, hNn, hR7n, hsn, hen⟩ := sloop V ω hL m (t1 + 2) s1 p1 n0 n1 n2 n3 n8 r7 r4 r5
    have E2 : oexec V ω prog (t1 + 2) s1 ((L * (Ts m + 2) + 2) + 10) =
        orun V ω b_rPost0 (t1 + 2 + (L * (Ts m + 2) + 2)) (withPc sn 61 2) := by
      rw [oexec_add, hE]
      exact body_run V ω prog _ _ _ split_rPost0 str_rPost0 10 len_rPost0 _ _ (by rw [prelen_rPost0]; rfl)
    rw [E1, E2]
    have q2 : sn.machine.N 2 = 1 := by rw [hNn 2 (by decide) (by decide), n2]
    have q3 : sn.machine.N 3 = 0 := by rw [hNn 3 (by decide) (by decide), n3]
    have q7 : sn.machine.N 7 = ρ := by rw [hNn 7 (by decide) (by decide), fN 7 (by decide), h7']
    have q12 : sn.machine.N 12 = 100 := by
      rw [hNn 12 (by decide) (by decide), fN 12 (by decide),
        nN 12 (by decide) (by decide) (by decide) (by decide) (by decide), h12]
    have q0 : sn.machine.R 0 = s0.machine.R 0 := by
      rw [hRn 0 (by decide) (by decide) (by decide), fR 0 (by decide),
        hR 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have q6 : sn.machine.R 6 = s0.machine.R 6 := by
      rw [hRn 6 (by decide) (by decide) (by decide), fR 6 (by decide),
        hR 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have qM : ∀ b, sn.machine.R (100 + b) = s.machine.R (100 + b) := by
      intro b; rw [hRn _ (by omega) (by omega) (by omega), fR _ (by omega)]
    have hY : sn.machine.R 7 = Yv V ω hL m t0 ρ := by rw [hR7n]; rfl
    simp (config := {decide := true}) only [Inv, b_rPost0, orun, ostepI, stepI, charge, withPc,
      Function.update_apply, ite_true, ite_false, q2, q3, q7, q12, q0, q6, hY]
    generalize hb0 : ⌊(Real.log (Yv V ω hL m t0 ρ) + s0.machine.R 0) / s0.machine.R 6⌋₊ = b0
    have hBk : BkV V ω hL m t0 (s0.machine.R 0) (s0.machine.R 6) ρ = b0 := hb0
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk a1 a2 a3 a4 a5 a6
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hRn k a1 a2 a3, fR k a1, hR k hk a1 a2 a3 a4 a5 a6]
    · intro k a1 a2 a3 a4 a5
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hNn k a2 a3, fN k a2, hN k a1 a2 a3 a4 a5]
    · intro b
      rw [cnt_succ, hBk]
      by_cases hb : b = b0
      · subst hb
        (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
        rw [qM, hM]
      · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
        rw [qM, hM, add_zero]
    · rw [hsn, fs, hs]; ring
    · rw [hen, fe, he]; ring

lemma cardf_succ (p : ℕ → Prop) [DecidablePred p] (k : ℕ) :
    (((Finset.range (k + 1)).filter p).card : ℝ) = (((Finset.range k).filter p).card : ℝ) + (if p k then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
  · simp

lemma trunc_step (F c : ℕ) (hF : F ≤ 2 * c + 1) :
    (1 : ℝ) - ((Int.floor ((F : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℤ) : ℝ) = if F < c + 1 then 1 else 0 := by
  have hc : (0 : ℝ) < ((c + 1 : ℕ) : ℝ) := by positivity
  split_ifs with h
  · have : Int.floor ((F : ℝ) / ((c + 1 : ℕ) : ℝ)) = 0 := by
      rw [Int.floor_eq_iff]; constructor
      · simp only [Int.cast_zero]; positivity
      · rw [div_lt_iff₀ hc]; push_cast; simp only [Int.cast_zero, zero_add, one_mul]; exact_mod_cast h
    rw [this]; simp
  · have : Int.floor ((F : ℝ) / ((c + 1 : ℕ) : ℝ)) = 1 := by
      rw [Int.floor_eq_iff]; constructor
      · rw [le_div_iff₀ hc]; push_cast; simp only [Int.cast_one, one_mul]; exact_mod_cast (by omega : c + 1 ≤ F)
      · rw [div_lt_iff₀ hc]; push_cast
        have : (F : ℝ) ≤ 2 * c + 1 := by exact_mod_cast hF
        linarith
    rw [this]; simp

set_option maxHeartbeats 2000000 in
lemma cloop (NB c t0 : ℕ) (cntN : ℕ → ℕ) (s0 : OracleState A) (hpc : s0.machine.pc = 73)
    (h2 : s0.machine.N 2 = 1) (h3 : s0.machine.N 3 = 0) (h5 : s0.machine.N 5 = NB) (h12 : s0.machine.N 12 = 100)
    (h13 : s0.machine.N 13 = 0) (hR14 : s0.machine.R 14 = ((c + 1 : ℕ) : ℝ)) (hR16 : s0.machine.R 16 = 0)
    (hR19 : s0.machine.R 19 = 0) (hmem : ∀ b, s0.machine.R (100 + b) = cntN b)
    (hF : ∀ k, ∑ b ∈ Finset.range k, cntN b ≤ 2 * c + 1) :
    ∃ sn : OracleState A, oexec V ω prog t0 s0 (NB * (9 + 2) + 2) = withPc sn 85 2 ∧
      (∀ k, k ≠ 16 → k ≠ 17 → k ≠ 18 → k ≠ 19 → k ≠ 20 → sn.machine.R k = s0.machine.R k) ∧
      (∀ k, k ≠ 11 → k ≠ 13 → sn.machine.N k = s0.machine.N k) ∧
      sn.machine.R 16 =
        (((Finset.range NB).filter (fun b => ∑ b' ∈ Finset.range (b + 1), cntN b' < c + 1)).card : ℝ) ∧
      sn.samples = s0.samples ∧ sn.evaluations = s0.evaluations := by
  let Inv : ℕ → OracleState A → Prop := fun k s =>
    s.machine.pc = 73 ∧ s.machine.N 13 = k ∧
    (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 18 → j ≠ 19 → j ≠ 20 → s.machine.R j = s0.machine.R j) ∧
    (∀ j, j ≠ 11 → j ≠ 13 → s.machine.N j = s0.machine.N j) ∧
    s.machine.R 19 = ((∑ b ∈ Finset.range k, cntN b : ℕ) : ℝ) ∧
    s.machine.R 16 = (((Finset.range k).filter (fun b => ∑ b' ∈ Finset.range (b + 1), cntN b' < c + 1)).card : ℝ) ∧
    s.samples = s0.samples ∧ s.evaluations = s0.evaluations
  have hloop := oloop V ω prog 73 85 13 5 84 9 get_cHead0 get_cHead1 get_cJmp0 Inv NB t0 ?_ ?_ s0
    ⟨hpc, h13, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, by simp [hR19], by simp [hR16], rfl, rfl⟩
  · obtain ⟨sn, ⟨_, _, hR, hN, _, h16, hsa, hev⟩, heq⟩ := hloop
    exact ⟨sn, heq, hR, hN, h16, hsa, hev⟩
  · rintro i s ⟨hp, h13', _, hN, _⟩
    refine ⟨hp, by rw [hN 3 (by decide) (by decide), h3], by rw [hN 2 (by decide) (by decide), h2], ?_⟩
    rw [h13', hN 5 (by decide) (by decide), h5]
  · rintro k s hk ⟨hp, h13', hR, hN, h19, h16, hsa, hev⟩
    rw [body_run V ω prog _ _ _ split_cBody0 str_cBody0 9 len_cBody0 _ _ (by rw [prelen_cBody0]; rfl)]
    have s2 : s.machine.N 2 = 1 := by rw [hN 2 (by decide) (by decide), h2]
    have s3 : s.machine.N 3 = 0 := by rw [hN 3 (by decide) (by decide), h3]
    have s12 : s.machine.N 12 = 100 := by rw [hN 12 (by decide) (by decide), h12]
    have s14 : s.machine.R 14 = ((c + 1 : ℕ) : ℝ) := by
      rw [hR 14 (by decide) (by decide) (by decide) (by decide) (by decide), hR14]
    have sM : s.machine.R (100 + k) = cntN k := by
      rw [hR _ (by omega) (by omega) (by omega) (by omega) (by omega), hmem]
    simp (config := {decide := true}) only [Inv, b_cBody0, orun, ostepI, stepI, charge, withPc,
      Function.update_apply, ite_true, ite_false, s2, s3, s12, s14, h13', sM, h19, h16]
    have hsum : ((∑ b ∈ Finset.range k, cntN b : ℕ) : ℝ) + (cntN k : ℝ) =
        ((∑ b ∈ Finset.range (k + 1), cntN b : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ]; push_cast; ring
    rw [hsum, trunc_step _ c (hF (k + 1))]
    refine ⟨trivial, trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, hsa, hev⟩
    · intro j a1 a2 a3 a4 a5
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hR j a1 a2 a3 a4 a5]
    · intro j a1 a2
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hN j a1 a2]
    · rfl
    · rw [cardf_succ]

lemma fib_sum (f : ℕ → ℕ) (r : ℕ) : ∀ k, ∑ b ∈ Finset.range k, ((Finset.range r).filter (fun x => f x = b)).card =
    ((Finset.range r).filter (fun x => f x < k)).card
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, fib_sum f r k, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
    · congr 1; ext x; simp only [Finset.mem_filter]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rw [Finset.disjoint_filter]; intro x _ h1 h2; omega

def Tstar (L m r NB : ℕ) : ℕ := 40 + ((r * (Tr L m + 2) + 2) + (1 + ((NB * (9 + 2) + 2) + 3)))

def cntN (hL : 0 < L) (m r : ℕ) (ε : ℝ) (b : ℕ) : ℕ :=
  ((Finset.range r).filter (fun x => BkV V ω hL m 40 (L : ℝ) (ε / 5) x = b)).card

set_option maxHeartbeats 2000000 in
lemma main_run (hL : 0 < L) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1) :
    let m := productSamples L ε
    let r := medianRepeats δ
    let sT := oracleState prog V [(L : ℝ), ε, δ] ω (Tstar L m r (NBV L ε))
    sT.machine.pc = 88 ∧ sT.samples = r * (L * m) ∧ sT.evaluations = r * (L * m) ∧
    sT.machine.R 3 = Real.exp (ε / 5 * (((Finset.range (NBV L ε)).filter
      (fun b => ∑ b' ∈ Finset.range (b + 1), cntN V ω hL m r ε b' < cV δ + 1)).card : ℝ) - L) := by
  intro m r sT
  obtain ⟨i_pc, hcf, i7, i16, i19, imem, isa, iev, -⟩ := init_eff V ω ε δ hε hδ
  set s40 := orun V ω b_init0 0 (oracleState prog V [(L : ℝ), ε, δ] ω 0) with hs40
  have E0 : sT = oexec V ω prog 40 s40 ((r * (Tr L m + 2) + 2) + (1 + ((NBV L ε * (9 + 2) + 2) + 3))) := by
    have e := ostate_add V ω prog [(L : ℝ), ε, δ] 0 (Tstar L m r (NBV L ε))
    rw [zero_add] at e
    rw [show sT = oracleState prog V [(L : ℝ), ε, δ] ω (Tstar L m r (NBV L ε)) from rfl, e, Tstar, oblk V ω prog _ _ _ split_init0 str_init0 40 len_init0 _ _ _ (by rw [prelen_init0]; rfl)]
  obtain ⟨sR, hER, hRR, hNR, hMR, hsR, heR⟩ := rloop V ω hL m r 40 s40 i_pc hcf.n0 hcf.n1 hcf.n2 hcf.n3 hcf.n4 i7
    hcf.n12 hcf.r4 hcf.r5 imem
  rw [hcf.r0, hcf.r6] at hMR
  set s73 := orun V ω b_cPre0 (40 + (r * (Tr L m + 2) + 2)) (withPc sR 72 2) with hs73
  have E1 : sT = oexec V ω prog (40 + (r * (Tr L m + 2) + 2) + 1) s73 ((NBV L ε * (9 + 2) + 2) + 3) := by
    rw [E0, oexec_add, hER, oblk V ω prog _ _ _ split_cPre0 str_cPre0 1 len_cPre0 _ _ _ (by rw [prelen_cPre0]; rfl)]
  have hR' : ∀ k, k < 100 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 17 → k ≠ 18 → s73.machine.R k = s40.machine.R k := by
    intro k a1 a2 a3 a4 a5 a6 a7
    simp only [hs73, b_cPre0, orun, ostepI, stepI, withPc]; exact hRR k a1 a2 a3 a4 a5 a6 a7
  have hN' : ∀ k, k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 13 → s73.machine.N k = s40.machine.N k := by
    intro k a1 a2 a3 a4 a5 a6
    simp only [hs73, b_cPre0, orun, ostepI, stepI, withPc, Function.update_apply, if_neg a6]
    exact hNR k a1 a2 a3 a4 a5
  have p73 : s73.machine.pc = 73 := rfl
  have n13 : s73.machine.N 13 = 0 := by simp [hs73, b_cPre0, orun, ostepI, stepI, withPc]
  have m73 : ∀ b, s73.machine.R (100 + b) = (cntN V ω hL m r ε b : ℝ) := by
    intro b; simp only [hs73, b_cPre0, orun, ostepI, stepI, withPc]; rw [hMR b]; rfl
  have hF : ∀ k, ∑ b ∈ Finset.range k, cntN V ω hL m r ε b ≤ 2 * cV δ + 1 := by
    intro k; unfold cntN; rw [fib_sum]
    calc _ ≤ (Finset.range r).card := Finset.card_filter_le _ _
      _ = 2 * cV δ + 1 := by rw [Finset.card_range]; rfl
  obtain ⟨sC, hEC, hRC, hNC, h16C, hsC, heC⟩ := cloop V ω (NBV L ε) (cV δ) (40 + (r * (Tr L m + 2) + 2) + 1)
    (cntN V ω hL m r ε) s73 p73
    (by rw [hN' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.n2])
    (by rw [hN' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.n3])
    (by rw [hN' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.n5])
    (by rw [hN' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.n12]) n13
    (by rw [hR' 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.r14])
    (by rw [hR' 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), i16])
    (by rw [hR' 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), i19])
    m73 hF
  have E2 : sT = orun V ω b_fin0 (40 + (r * (Tr L m + 2) + 2) + 1 + (NBV L ε * (9 + 2) + 2)) (withPc sC 85 2) := by
    rw [E1, oexec_add, hEC]
    exact body_run V ω prog _ _ _ split_fin0 str_fin0 3 len_fin0 _ _ (by rw [prelen_fin0]; rfl)
  have c6 : sC.machine.R 6 = ε / 5 := by
    rw [hRC 6 (by decide) (by decide) (by decide) (by decide) (by decide),
      hR' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.r6]
  have c0 : sC.machine.R 0 = L := by
    rw [hRC 0 (by decide) (by decide) (by decide) (by decide) (by decide),
      hR' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcf.r0]
  have hs73s : s73.samples = sR.samples := rfl
  have hs73e : s73.evaluations = sR.evaluations := rfl
  have fin : ∀ t, (orun V ω b_fin0 t (withPc sC 85 2)).machine.pc = 88 ∧
      (orun V ω b_fin0 t (withPc sC 85 2)).samples = sC.samples ∧
      (orun V ω b_fin0 t (withPc sC 85 2)).evaluations = sC.evaluations ∧
      (orun V ω b_fin0 t (withPc sC 85 2)).machine.R 3 =
        Real.exp (sC.machine.R 6 * sC.machine.R 16 - sC.machine.R 0) := by
    intro t
    simp (config := {decide := true}) only [b_fin0, orun, ostepI, stepI, withPc, Function.update_apply,
      ite_true, ite_false]
  obtain ⟨f1, f2, f3, f4⟩ := fin (40 + (r * (Tr L m + 2) + 2) + 1 + (NBV L ε * (9 + 2) + 2))
  rw [E2]
  refine ⟨f1, ?_, ?_, ?_⟩
  · rw [f2, hsC, hs73s, hsR, isa, zero_add]
  · rw [f3, heC, hs73e, heR, iev, zero_add]
  · rw [f4, c6, c0, h16C]

lemma halt_stay (t : ℕ) (s : OracleState A) (h : s.machine.pc = 88) : oracleStep prog V ω t s = s := by
  rw [ostep_eq V ω prog t s _ (h ▸ get_halt0)]
  rfl

lemma state_stay (input : List ℝ) (T : ℕ) (h : (oracleState prog V input ω T).machine.pc = 88) :
    ∀ n, oracleState prog V input ω (T + n) = oracleState prog V input ω T
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, oracleState, state_stay input T h n, halt_stay V ω _ _ h]

lemma step_arith (P : OracleProgram) (t : ℕ) (s : OracleState A) :
    (oracleStep P V ω t s).arithmetic ≤ s.arithmetic + 1 := by
  unfold oracleStep
  split
  · omega
  · simp only; split <;> omega
  · split <;> simp
  · simp

lemma arith_le (P : OracleProgram) (input : List ℝ) : ∀ t, (oracleState P V input ω t).arithmetic ≤ t
  | 0 => le_refl _
  | t + 1 => by
    have := step_arith V ω P t (oracleState P V input ω t)
    have := arith_le P input t
    simp only [oracleState]; omega

/-- step invariant on the counter registers -/
def Q (L m : ℕ) (s : OracleState A) : Prop :=
  (s.machine.pc ≤ 43 ∨ s.machine.pc = 71 → s.samples = m * L * s.machine.N 7) ∧
  ((44 ≤ s.machine.pc ∧ s.machine.pc ≤ 47) ∨ s.machine.pc = 60 →
    s.machine.N 8 ≤ L ∧ s.samples = m * L * s.machine.N 7 + m * s.machine.N 8) ∧
  (s.machine.pc = 45 → s.machine.N 8 = L) ∧
  (46 ≤ s.machine.pc ∧ s.machine.pc ≤ 59 → s.machine.N 8 < L) ∧
  (s.machine.pc = 48 ∨ s.machine.pc = 50 ∨ s.machine.pc = 56 →
    s.machine.N 9 ≤ m ∧ s.samples = m * L * s.machine.N 7 + m * s.machine.N 8 + s.machine.N 9) ∧
  (s.machine.pc = 50 → s.machine.N 9 < m) ∧
  (51 ≤ s.machine.pc ∧ s.machine.pc ≤ 55 →
    s.machine.N 9 < m ∧ s.samples = m * L * s.machine.N 7 + m * s.machine.N 8 + s.machine.N 9 + 1) ∧
  (s.machine.pc = 49 ∨ (57 ≤ s.machine.pc ∧ s.machine.pc ≤ 59) →
    s.samples = m * L * s.machine.N 7 + m * s.machine.N 8 + m) ∧
  (61 ≤ s.machine.pc ∧ s.machine.pc ≤ 70 → s.samples = m * L * s.machine.N 7 + m * L)

def J (L m : ℕ) (s : OracleState A) : Prop :=
  40 ≤ s.machine.pc ∧ s.machine.pc ≤ 88 ∧ s.machine.N 0 = L ∧ s.machine.N 1 = m ∧ s.machine.N 2 = 1 ∧
    s.machine.N 3 = 0 ∧ Q L m s

set_option maxHeartbeats 4000000 in
lemma J_step (m t : ℕ) (s : OracleState A) (hJ : J L m s) : J L m (oracleStep prog V ω t s) := by
  obtain ⟨⟨pc, R, N⟩, pts, S, E, Ar⟩ := s
  obtain ⟨h40, h88, h0, h1, h2, h3, hQ⟩ := hJ
  simp only at h40 h88 h0 h1 h2 h3
  unfold Q at hQ
  simp only at hQ
  interval_cases pc
  all_goals rw [ostep_eq V ω prog t _ _ (by rfl)]
  all_goals simp only [ostepI, stepI, charge]
  all_goals try split_ifs
  all_goals simp (config := {decide := true}) only [J, Q, Function.update_apply, ite_true, ite_false,
    Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, h0, h1, h2, h3, true_implies, false_implies,
    and_true, true_and, and_self] at hQ ⊢
  all_goals first | omega | (have e8 : N 8 = L := by omega
                             rw [e8] at hQ; omega)

lemma pc_early (input : List ℝ) (t : ℕ) (ht : t ≤ 40) : (oracleState prog V input ω t).machine.pc = t := by
  have e := ostate_add V ω prog input 0 t
  rw [zero_add] at e
  have hl : (b_init0.take t).length = t := by rw [List.length_take, len_init0]; omega
  have hsub : (prog.drop 0).take (b_init0.take t).length = b_init0.take t := by
    rw [hl, List.drop_zero, split_rHead0, List.take_append_of_le_length (by rw [len_init0]; omega)]
  have hstr : ∀ ins ∈ b_init0.take t, ostraight ins := fun ins h => str_init0 ins (List.mem_of_mem_take h)
  have := oexec_block V ω prog 0 (b_init0.take t) hsub hstr 0 (oracleState prog V input ω 0) rfl
  rw [hl] at this
  rw [e, this, orun_pc V ω _ _ _ hstr, hl, show (oracleState prog V input ω 0).machine.pc = 0 from rfl, zero_add]

set_option maxRecDepth 8000 in
lemma J_all (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1) :
    ∀ n, J L (productSamples L ε) (oracleState prog V [(L : ℝ), ε, δ] ω (40 + n))
  | 0 => by
    obtain ⟨i_pc, hcf, i7, -, -, -, isa, -, -⟩ := init_eff V ω ε δ hε hδ
    have e := ostate_add V ω prog [(L : ℝ), ε, δ] 0 40
    rw [zero_add] at e
    rw [Nat.add_zero, e, body_run V ω prog _ _ _ split_init0 str_init0 40 len_init0 _ _ (by rw [prelen_init0]; rfl)]
    refine ⟨by simp [i_pc], by simp [i_pc], hcf.n0, hcf.n1, hcf.n2, hcf.n3, ?_⟩
    unfold Q
    rw [i_pc, isa, i7]
    simp
  | n + 1 => by
    rw [← Nat.add_assoc, oracleState]
    exact J_step V ω _ _ _ (J_all ε δ hε hδ n)

set_option maxRecDepth 8000 in
lemma prescribed (hL : 0 < L) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1) (b : ℕ) :
    PrescribedStages (L := L) prog V [(L : ℝ), ε, δ] (productSamples L ε) b := by
  intro ω t _ s dst src hget
  rcases Nat.lt_or_ge t 40 with ht | ht
  · have hp := pc_early V ω [(L : ℝ), ε, δ] t ht.le
    simp only [s, hp] at hget
    interval_cases t <;> exact nomatch hget
  · obtain ⟨n, rfl⟩ : ∃ n, t = 40 + n := ⟨t - 40, by omega⟩
    obtain ⟨h40, h88, -, -, -, -, hQ⟩ := J_all V ω ε δ hε hδ n
    simp only [s] at hget ⊢
    generalize oracleState prog V [(L : ℝ), ε, δ] ω (40 + n) = st at h40 h88 hQ hget ⊢
    obtain ⟨⟨pc, R, N⟩, pts, S, E, Ar⟩ := st
    simp only at h40 h88 hget ⊢
    unfold Q at hQ
    simp only at hQ
    interval_cases pc
    all_goals first | (cases hget; done) | skip
    cases hget
    obtain ⟨-, -, -, h8, hS, h9, -⟩ := hQ
    have h8 := h8 ⟨by norm_num, by norm_num⟩
    have hS := (hS (by norm_num)).2
    have h9 := h9 rfl
    have hm : 0 < productSamples L ε := by omega
    rw [hS, show productSamples L ε * L * N 7 + productSamples L ε * N 8 + N 9 =
      productSamples L ε * (L * N 7 + N 8) + N 9 by ring, Nat.mul_add_div hm, Nat.div_eq_of_lt h9,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h8]

end Loops
end TFIMPhaseDiagram.Classical.P16P


-- ===== scratch/P16F.lean =====

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

namespace TFIMPhaseDiagram.Classical.P16F
open TFIMPhaseDiagram.Classical P16 P16P

lemma rat0 : ∃ q : ℚ, (0:ℝ) = (q:ℝ) := ⟨0, by simp⟩
lemma rat1 : ∃ q : ℚ, (1:ℝ) = (q:ℝ) := ⟨1, by simp⟩
lemma rat2 : ∃ q : ℚ, (2:ℝ) = (q:ℝ) := ⟨2, by norm_num⟩
lemma rat5 : ∃ q : ℚ, (5:ℝ) = (q:ℝ) := ⟨5, by norm_num⟩
lemma rat10 : ∃ q : ℚ, (10:ℝ) = (q:ℝ) := ⟨10, by norm_num⟩
lemma rat16 : ∃ q : ℚ, (16:ℝ) = (q:ℝ) := ⟨16, by norm_num⟩

lemma adm : OracleAdmissible P16P.prog := by
  unfold OracleAdmissible P16P.prog
  simp only [List.forall_mem_append, P16P.b_init0, P16P.b_rHead0, P16P.b_rHead1, P16P.b_rPre0, P16P.b_sHead0, P16P.b_sHead1, P16P.b_sPre0, P16P.b_mHead0, P16P.b_mHead1, P16P.b_mBody0, P16P.b_mJmp0, P16P.b_sPost0, P16P.b_sJmp0, P16P.b_rPost0, P16P.b_rJmp0, P16P.b_cPre0, P16P.b_cHead0, P16P.b_cHead1, P16P.b_cBody0, P16P.b_cJmp0, P16P.b_fin0, P16P.b_halt0, List.forall_mem_cons, AllowedInstruction, rat0, rat1, rat2,
    rat5, rat10, rat16, and_true, true_and, implies_true, and_self, List.not_mem_nil, IsEmpty.forall_iff]

lemma uniq {P x y u v : ℕ} (hu : u < P) (hv : v < P) (h : x * P + u = y * P + v) : x = y ∧ u = v := by
  have hP : 0 < P := by omega
  have h1 : (x * P + u) / P = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hu, zero_add]
  have h2 : (y * P + v) / P = y := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hv, zero_add]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy; exact ⟨rfl, by omega⟩

def Tm (L m r : ℕ) (ρ : Fin r) (ij : Fin L × Fin m) : ℕ :=
  40 + ρ.val * (Tr L m + 2) + 1 + 2 + ij.1.val * (Ts m + 2) + 1 + 2 + ij.2.val * (6 + 2) + 1

lemma T_inj (L m r : ℕ) : ∀ a b c d, Tm L m r a b = Tm L m r c d → a = c ∧ b = d := by
  intro a b c d h
  rcases b with ⟨i, j⟩; rcases d with ⟨k, l⟩
  simp only [Tm] at h
  have hP2 : Ts m + 2 = 8 * m + 9 := by unfold Ts; ring
  have hP1 : Tr L m + 2 = L * (Ts m + 2) + 16 := by unfold Tr; ring
  have hi := i.isLt; have hj := j.isLt; have hk := k.isLt; have hl := l.isLt
  have e : a.val * (Tr L m + 2) + (i.val * (Ts m + 2) + j.val * 8) =
      c.val * (Tr L m + 2) + (k.val * (Ts m + 2) + l.val * 8) := by omega
  have b1 : ∀ (i' : Fin L) (j' : Fin m), i'.val * (Ts m + 2) + j'.val * 8 < Tr L m + 2 := by
    intro i' j'
    have hmul := Nat.mul_le_mul_right (Ts m + 2) (show i'.val + 1 ≤ L from i'.isLt)
    have := j'.isLt
    rw [Nat.add_mul, one_mul] at hmul
    omega
  obtain ⟨h1, h2⟩ := uniq (b1 i j) (b1 k l) e
  have c1 : j.val * 8 < Ts m + 2 := by rw [hP2]; omega
  have c2 : l.val * 8 < Ts m + 2 := by rw [hP2]; omega
  obtain ⟨h3, h4⟩ := uniq c1 c2 h2
  exact ⟨Fin.ext h1, Prod.ext (Fin.ext h3) (Fin.ext (show j.val = l.val by omega))⟩

lemma time_bound (L m r NB : ℕ) (hL : 1 ≤ L) (hm : 1 ≤ m) (hr : 1 ≤ r) (hNB : NB ≤ m + 1) :
    Tstar L m r NB + 1 ≤ 200 * ((L * m) * r) := by
  unfold Tstar Tr Ts
  have a1 : r * L ≤ r * L * m := Nat.le_mul_of_pos_right _ hm
  have a2 : r ≤ r * L := Nat.le_mul_of_pos_right _ hL
  have a3 : m ≤ L * m := Nat.le_mul_of_pos_left m hL
  have a4 : L * m ≤ L * m * r := Nat.le_mul_of_pos_right _ hr
  have a5 : 1 ≤ L * m := Nat.mul_pos hL hm
  nlinarith

section Conv
variable {A : Type} {L : ℕ} (V : A → ℝ) (ω : ℕ → Fin L → A)

lemma Yv_eq (hL : 0 < L) (m r : ℕ) (ρ : Fin r) :
    Yv V ω hL m 40 ρ.val = Yr L V (fun ij : Fin L × Fin m => ω (Tm L m r ρ ij) ij.1) := by
  unfold Yv Yr
  rw [← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  unfold ssum
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold fv
  rw [mul_one_div]
  have : (⟨i.val % L, Nat.mod_lt _ hL⟩ : Fin L) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [this]; rfl

lemma fin_card (r : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun x : Fin r => p x.val)).card = ((Finset.range r).filter p).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun i => if p i then 1 else 0) r

lemma ans_eq (hL : 0 < L) (m r NB c : ℕ) (ε : ℝ) :
    ((Finset.range NB).filter (fun b => ∑ b' ∈ Finset.range (b + 1), cntN V ω hL m r ε b' < c + 1)).card =
      ansB (fun ρ : Fin r => BkV V ω hL m 40 (L : ℝ) (ε / 5) ρ.val) NB (c + 1) := by
  unfold ansB Fc
  congr 1
  apply Finset.filter_congr
  intro b _
  unfold cntN
  rw [fib_sum, ← fin_card]
  simp only [Nat.lt_succ_iff]

lemma Yr_bounds {m : ℕ} (hL : 0 < L) (hm : 0 < m) (hV : ∀ x, |V x| ≤ (L : ℝ)) (ξ : Fin L × Fin m → A) :
    Real.exp (-(L : ℝ)) ≤ Yr L V ξ ∧ Yr L V ξ ≤ Real.exp (L : ℝ) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : ∀ x, Real.exp (-1) ≤ Real.exp (V x / L) ∧ Real.exp (V x / L) ≤ Real.exp 1 := by
    intro x
    have h := abs_le.mp (hV x)
    constructor <;> apply Real.exp_le_exp.mpr
    · rw [le_div_iff₀ hL']; linarith
    · rw [div_le_iff₀ hL']; linarith
  have hf : ∀ i : Fin L, Real.exp (-1) ≤ (∑ j : Fin m, Real.exp (V (ξ (i, j)) / L)) / m ∧
      (∑ j : Fin m, Real.exp (V (ξ (i, j)) / L)) / m ≤ Real.exp 1 := by
    intro i
    constructor
    · rw [le_div_iff₀ hm']
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hx (ξ (i, j))).1)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using this
    · rw [div_le_iff₀ hm']
      have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => (hx (ξ (i, j))).2)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_comm] using this
  have e1 : ∏ _i : Fin L, Real.exp (-1) = Real.exp (-(L : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf
  have e2 : ∏ _i : Fin L, Real.exp 1 = Real.exp (L : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]; ring_nf
  unfold Yr
  constructor
  · rw [← e1]; exact Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => (hf i).1)
  · rw [← e2]
    exact Finset.prod_le_prod (fun i _ => le_trans (Real.exp_pos _).le (hf i).1) (fun i _ => (hf i).2)

end Conv
theorem prop_16 : ∃ (P : OracleProgram) (a : ℕ), OracleAdmissible P ∧ 0 < a ∧
  ∀ (A : Type) (mA : MeasurableSpace A) (ν : Measure A), IsProbabilityMeasure ν →
  ∀ (L : ℕ), 1 ≤ L → ∀ (V : A → ℝ), Measurable V → (∀ x, |V x| ≤ (L : ℝ)) →
  ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
  ∀ (approx : Fin L → Measure A), (∀ i, IsProbabilityMeasure (approx i)) →
  (∀ i, tv (approx i) (tilt ν (fun x => (i.val / (L : ℝ))*V x)) ≤
    1/(8*(baseSamples L ε : ℝ))) →
  let K' := totalSamples L ε δ
  let input := [(L : ℝ), ε, δ]
  let out := oracleOutput (L := L) P V input (a*K')
  (∀ ω : ℕ → Fin L → A, ∃ t, t+1 ≤ a*K' ∧
    let s := oracleState P V input ω t
    oracleHalted P s ∧ s.samples = K' ∧ s.evaluations = K' ∧ s.arithmetic ≤ a*K') ∧
  PrescribedStages (L := L) P V input (productSamples L ε) (a*K') ∧
  Measurable out ∧
  (∀ ω, 0 < out ω) ∧
  1-δ ≤ (oracleTapeLaw approx).real {ω |
    (1-ε)*(∫ x, Real.exp (V x) ∂ν) ≤ out ω ∧
    out ω ≤ (1+ε)*(∫ x, Real.exp (V x) ∂ν)} := by
  refine ⟨P16P.prog, 200, adm, by norm_num, ?_⟩
  intro A mA ν hν L hL V hVm hV ε δ hε0 hε1 hδ0 hδ1 approx hap htv K' input out
  have hL0 : 0 < L := hL
  have hrun : ∀ ω : ℕ → Fin L → A,
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L (productSamples L ε) (medianRepeats δ) (NBV L ε))).machine.pc = 88 ∧
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L (productSamples L ε) (medianRepeats δ) (NBV L ε))).samples =
        medianRepeats δ * (L * productSamples L ε) ∧
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L (productSamples L ε) (medianRepeats δ) (NBV L ε))).evaluations =
        medianRepeats δ * (L * productSamples L ε) ∧
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L (productSamples L ε) (medianRepeats δ) (NBV L ε))).machine.R 3 =
        Real.exp (ε / 5 * (((Finset.range (NBV L ε)).filter (fun b => ∑ b' ∈ Finset.range (b + 1),
          cntN V ω hL0 (productSamples L ε) (medianRepeats δ) ε b' < cV δ + 1)).card : ℝ) - L) :=
    by intro ω; have h := main_run V ω hL0 ε δ hε0 ⟨hδ0, hδ1⟩; simp only at h; exact h
  set m := productSamples L ε with hm_def
  set r := medianRepeats δ with hr_def
  set c := cV δ with hc_def
  set NB := NBV L ε with hNB_def
  have hK : K' = (L * m) * r := rfl
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by positivity)))
  have hr1 : 1 ≤ r := by simp [r, medianRepeats]
  have hNB : NB ≤ m + 1 := by
    have h : 10 * (L : ℝ) / ε ≤ 16 * Real.exp 2 * (L : ℝ) / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      have he : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hL' : (0 : ℝ) ≤ L := by positivity
      have h1 : (L : ℝ) * ε ^ 2 ≤ L * ε := by
        apply mul_le_mul_of_nonneg_left _ hL'; nlinarith
      have h2 : (L : ℝ) * ε ≤ Real.exp 2 * (L * ε) := by
        have : 0 ≤ (L : ℝ) * ε := by positivity
        nlinarith
      nlinarith
    have := (Nat.floor_le_ceil (10 * (L : ℝ) / ε)).trans (Nat.ceil_mono h)
    simp only [NB, NBV, m, productSamples]; omega
  have hTb := time_bound L m r NB hL hm1 hr1 hNB
  have hstay : ∀ ω : ℕ → Fin L → A, oracleState P16P.prog V [(L : ℝ), ε, δ] ω (200 * K') =
      oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L m r NB) := by
    intro ω
    obtain ⟨k, hk⟩ : ∃ k, 200 * K' = Tstar L m r NB + k := ⟨200 * K' - Tstar L m r NB, by omega⟩
    rw [hk]; exact state_stay V ω [(L : ℝ), ε, δ] _ (hrun ω).1 k
  have hout : ∀ ω, out ω = Real.exp (ε / 5 *
      (ansB (fun ρ : Fin r => BkV V ω hL0 m 40 (L : ℝ) (ε / 5) ρ.val) NB (c + 1) : ℝ) - L) := by
    intro ω
    show (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (200 * K')).machine.R input.length = _
    rw [hstay ω, show ([(L : ℝ), ε, δ] : List ℝ).length = 3 from rfl, (hrun ω).2.2.2, ans_eq]
  have hBk : ∀ ρ : ℕ, Measurable (fun ω : ℕ → Fin L → A => BkV V ω hL0 m 40 (L : ℝ) (ε / 5) ρ) := by
    intro ρ
    unfold BkV Yv ssum fv
    refine Measurable.nat_floor (((Measurable.log ?_).add_const _).div_const _)
    refine Finset.measurable_prod _ (fun i _ => ?_)
    refine Measurable.div_const (Finset.measurable_sum _ (fun j _ => ?_)) _
    exact Measurable.exp ((hVm.comp ((measurable_pi_apply _).comp (measurable_pi_apply _))).mul_const _)
  have hΦ : Measurable (fun ω : ℕ → Fin L → A => fun ρ : Fin r => BkV V ω hL0 m 40 (L : ℝ) (ε / 5) ρ.val) :=
    measurable_pi_lambda _ (fun ρ => hBk ρ.val)
  have hG : Measurable (fun f : Fin r → ℕ => ansB f NB (c + 1)) := measurable_of_countable _
  have hmeas : Measurable out := by
    have : out = fun ω => Real.exp (ε / 5 *
      (ansB (fun ρ : Fin r => BkV V ω hL0 m 40 (L : ℝ) (ε / 5) ρ.val) NB (c + 1) : ℝ) - L) := funext hout
    rw [this]
    exact Real.measurable_exp.comp (((measurable_from_nat.comp (hG.comp hΦ)).const_mul _).sub_const _)
  refine ⟨?_, prescribed V hL0 ε δ hε0 ⟨hδ0, hδ1⟩ (200 * K'), hmeas, fun ω => by rw [hout]; exact Real.exp_pos _, ?_⟩
  · intro ω
    obtain ⟨h88, hs, he, -⟩ := hrun ω
    refine ⟨Tstar L m r NB, by rw [hK]; exact hTb, ?_⟩
    show oracleHalted P16P.prog (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L m r NB)) ∧
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L m r NB)).samples = K' ∧
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L m r NB)).evaluations = K' ∧
      (oracleState P16P.prog V [(L : ℝ), ε, δ] ω (Tstar L m r NB)).arithmetic ≤ 200 * K'
    refine ⟨Or.inr (by rw [h88]; exact get_halt0), by rw [hs, hK]; ring, by rw [he, hK]; ring, ?_⟩
    have := arith_le V ω P16P.prog [(L : ℝ), ε, δ] (Tstar L m r NB)
    omega
  · have hS : MeasurableSet {ω : ℕ → Fin L → A | (1 - ε) * (∫ x, Real.exp (V x) ∂ν) ≤ out ω ∧
        out ω ≤ (1 + ε) * (∫ x, Real.exp (V x) ∂ν)} :=
      (measurableSet_le measurable_const hmeas).inter (measurableSet_le hmeas measurable_const)
    refine prob_main (ν := ν) hL hVm hV ε δ ⟨hε0, hε1⟩ ⟨hδ0, hδ1⟩ approx hap htv c r rfl (Nat.le_ceil _)
      (Tm L m r) (T_inj L m r) _ hS ?_
    intro ω hcount
    set Y : Fin r → ℝ := fun ρ => Yr L V (fun ij : Fin L × Fin m => ω (Tm L m r ρ ij) ij.1) with hY_def
    have hBkY : (fun ρ : Fin r => BkV V ω hL0 m 40 (L : ℝ) (ε / 5) ρ.val) =
        (fun ρ => ⌊(Real.log (Y ρ) + L) / (ε / 5)⌋₊) := by
      funext ρ; unfold BkV; rw [Yv_eq]
    have hYb : ∀ ρ, Real.exp (-(L : ℝ)) ≤ Y ρ ∧ Y ρ ≤ Real.exp L := fun ρ => Yr_bounds V hL0 (by omega) hV _
    have hYpos : ∀ ρ, 0 < Y ρ := fun ρ => lt_of_lt_of_le (Real.exp_pos _) (hYb ρ).1
    have hlog : ∀ ρ, -(L : ℝ) ≤ Real.log (Y ρ) ∧ Real.log (Y ρ) ≤ L := fun ρ =>
      ⟨(Real.le_log_iff_exp_le (hYpos ρ)).2 (hYb ρ).1, (Real.log_le_iff_le_exp (hYpos ρ)).2 (hYb ρ).2⟩
    have hB : ∀ ρ, ⌊(Real.log (Y ρ) + L) / (ε / 5)⌋₊ < NB := by
      intro ρ
      have h1 : (Real.log (Y ρ) + L) / (ε / 5) ≤ 10 * (L : ℝ) / ε := by
        rw [div_le_div_iff₀ (by positivity) hε0]; nlinarith [(hlog ρ).2]
      exact Nat.lt_succ_of_le (Nat.floor_mono h1)
    have hZpos := Zf_pos (ν := ν) hL hVm hV 1 (by norm_num)
    obtain ⟨o1, o2⟩ := out_bounds r c rfl Y (L : ℝ) (ε / 5) (Zf ν V 1) (eps1 ε) (by positivity) hZpos
      (eps1_bounds ε ⟨hε0, hε1⟩).2.1 hYpos (fun ρ => by linarith [(hlog ρ).1]) NB hB hcount
    have hZ1 : (∫ x, Real.exp (V x) ∂ν) = Zf ν V 1 := by unfold Zf; simp only [one_mul]
    show (1 - ε) * (∫ x, Real.exp (V x) ∂ν) ≤ out ω ∧ out ω ≤ (1 + ε) * (∫ x, Real.exp (V x) ∂ν)
    rw [hout ω, hBkY, hZ1]
    have ea := eps_arith ε ⟨hε0, hε1⟩
    have eb := (eps1_bounds ε ⟨hε0, hε1⟩).2.2
    constructor
    · calc (1 - ε) * Zf ν V 1 ≤ (1 - eps1 ε) * Real.exp (-(ε / 5)) * Zf ν V 1 :=
            mul_le_mul_of_nonneg_right ea hZpos.le
        _ = (1 - eps1 ε) * Zf ν V 1 * Real.exp (-(ε / 5)) := by ring
        _ ≤ _ := o1
    · calc _ ≤ (1 + eps1 ε) * Zf ν V 1 := o2
        _ ≤ (1 + ε) * Zf ν V 1 := mul_le_mul_of_nonneg_right (by linarith) hZpos.le

end TFIMPhaseDiagram.Classical.P16F


open TFIMPhaseDiagram.Classical in
theorem solution : ∃ (P : OracleProgram) (a : ℕ), OracleAdmissible P ∧ 0 < a ∧
  ∀ (A : Type) (mA : MeasurableSpace A) (ν : Measure A), IsProbabilityMeasure ν →
  ∀ (L : ℕ), 1 ≤ L → ∀ (V : A → ℝ), Measurable V → (∀ x, |V x| ≤ (L : ℝ)) →
  ∀ (ε δ : ℝ), 0 < ε → ε < 1 → 0 < δ → δ < 1 →
  ∀ (approx : Fin L → Measure A), (∀ i, IsProbabilityMeasure (approx i)) →
  (∀ i, tv (approx i) (tilt ν (fun x => (i.val / (L : ℝ))*V x)) ≤
    1/(8*(baseSamples L ε : ℝ))) →
  let K' := totalSamples L ε δ
  let input := [(L : ℝ), ε, δ]
  let out := oracleOutput (L := L) P V input (a*K')
  (∀ ω : ℕ → Fin L → A, ∃ t, t+1 ≤ a*K' ∧
    let s := oracleState P V input ω t
    oracleHalted P s ∧ s.samples = K' ∧ s.evaluations = K' ∧ s.arithmetic ≤ a*K') ∧
  PrescribedStages (L := L) P V input (productSamples L ε) (a*K') ∧
  Measurable out ∧
  (∀ ω, 0 < out ω) ∧
  1-δ ≤ (oracleTapeLaw approx).real {ω |
    (1-ε)*(∫ x, Real.exp (V x) ∂ν) ≤ out ω ∧
    out ω ≤ (1+ε)*(∫ x, Real.exp (V x) ∂ν)} :=
  TFIMPhaseDiagram.Classical.P16F.prop_16
