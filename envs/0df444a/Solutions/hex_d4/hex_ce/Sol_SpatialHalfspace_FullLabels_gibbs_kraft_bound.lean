-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.gibbs_kraft_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:16:27.482434+00:00
-- url     : https://prove2.me/submissions/47d39b34-be09-4548-8f57-e5bc6a385635

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace GKAux

lemma ae_atom_ne_zero {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) : ∀ᵐ x ∂μ, μ {x} ≠ 0 := by
  rw [ae_iff]
  have hZ : MeasurableSet {x : X | ¬ μ {x} ≠ 0} := (Set.to_countable _).measurableSet
  rw [← lintegral_indicator_one hZ, lintegral_countable']
  apply ENNReal.tsum_eq_zero.2
  intro x
  by_cases hx : μ {x} = 0
  · simp [hx]
  · simp [Set.indicator, hx]

end GKAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : Type*} [Countable τ] [MeasurableSpace τ]
    [MeasurableSingletonClass τ]
    (Ψ : Ω → (ι → Bool)) (T : Ω → τ) (hΨ : Measurable Ψ) (hT : Measurable T)
    (hunif : ∀ ψ, P (Ψ ⁻¹' {ψ}) ≤ ((2 : ℝ≥0∞) ^ Fintype.card ι)⁻¹)
    (len : τ → ℕ∞) (C : Set τ) (hfin : ∀ c ∈ C, len c ≠ ⊤)
    (hkraft : ∑' c : C, (2⁻¹ : ℝ≥0∞) ^ (len c).toNat ≤ 1)
    (hTC : ∀ᵐ ω ∂P, T ω ∈ C)
    (g : τ → (ι → Bool)) (r : ℕ) (B : ℝ) (hB1 : 1 ≤ B)
    (hB : ∀ c : ι → Bool, ((Finset.univ.filter fun ψ : ι → Bool => hammingDist ψ c ≤ r).card : ℝ) ≤ B) :
    ENNReal.ofReal (((Fintype.card ι : ℝ) - Real.logb 2 B) *
        (P {ω | hammingDist (Ψ ω) (g (T ω)) ≤ r}).toReal) ≤
      ∫⁻ ω, (len (T ω) : ℝ≥0∞) ∂P + 1 := by
  classical
  set k := Fintype.card ι with hk
  let X : Ω → τ × (ι → Bool) := fun ω => (T ω, Ψ ω)
  have hX : Measurable X := hT.prodMk hΨ
  set μX := P.map X with hμX
  let pR : τ × (ι → Bool) → ℝ := fun x => (μX {x}).toReal
  let good : τ × (ι → Bool) → Prop := fun x => hammingDist x.2 (g x.1) ≤ r
  let wR : τ × (ι → Bool) → ℝ := fun x => if good x then 1 / (2 * B) else 1 / (2 * 2 ^ k)
  let qR : τ × (ι → Bool) → ℝ := fun x => (1 / 2 : ℝ) ^ (len x.1).toNat * wR x
  have hB0 : 0 < B := by linarith
  have hw_pos : ∀ x, 0 < wR x := by intro x; simp only [wR]; split_ifs <;> positivity
  have hq_pos : ∀ x, 0 < qR x := fun x => mul_pos (by positivity) (hw_pos x)
  -- sum of the decoder weights
  have hsumw : ∀ c, ∑ ψ : ι → Bool, wR (c, ψ) ≤ 1 := by
    intro c
    simp only [wR, good]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 := hB (g c)
    have h2 : ((Finset.univ.filter fun ψ : ι → Bool => ¬ hammingDist ψ (g c) ≤ r).card : ℝ) ≤ 2 ^ k := by
      have : (Finset.univ.filter fun ψ : ι → Bool => ¬ hammingDist ψ (g c) ≤ r).card ≤ 2 ^ k := by
        calc _ ≤ (Finset.univ : Finset (ι → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ k := by simp [hk]
      exact_mod_cast this
    have e1 : ((Finset.univ.filter fun ψ : ι → Bool => hammingDist ψ (g c) ≤ r).card : ℝ) * (1 / (2 * B))
        ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have e2 : ((Finset.univ.filter fun ψ : ι → Bool => ¬ hammingDist ψ (g c) ≤ r).card : ℝ) *
        (1 / (2 * 2 ^ k)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  -- Kraft for the joint weights
  have hkraftq : ∑' x : τ × (ι → Bool), (if x.1 ∈ C then ENNReal.ofReal (qR x) else 0) ≤ 1 := by
    rw [ENNReal.tsum_prod']
    calc ∑' (c : τ) (ψ : ι → Bool), (if (c, ψ).1 ∈ C then ENNReal.ofReal (qR (c, ψ)) else 0)
        ≤ ∑' c : τ, C.indicator (fun c => (2⁻¹ : ℝ≥0∞) ^ (len c).toNat) c := by
          refine ENNReal.tsum_le_tsum fun c => ?_
          rw [tsum_fintype]
          by_cases hc : c ∈ C
          · simp only [hc, if_true, Set.indicator_of_mem hc]
            rw [← ENNReal.ofReal_sum_of_nonneg (fun ψ _ => (hq_pos _).le)]
            simp only [qR]
            rw [← Finset.mul_sum]
            calc ENNReal.ofReal ((1 / 2 : ℝ) ^ (len c).toNat * ∑ ψ, wR (c, ψ))
                ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (len c).toNat) := by
                  apply ENNReal.ofReal_le_ofReal
                  exact mul_le_of_le_one_right (by positivity) (hsumw c)
              _ = (2⁻¹ : ℝ≥0∞) ^ (len c).toNat := by
                  rw [ENNReal.ofReal_pow (by norm_num)]; congr 1
                  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
          · simp [hc]
      _ = ∑' c : C, (2⁻¹ : ℝ≥0∞) ^ (len c).toNat := (tsum_subtype C _).symm
      _ ≤ 1 := hkraft
  -- the Gibbs integral
  let Fq : Ω → ℝ := fun ω => qR (X ω) / pR (X ω)
  have hFq_nn : ∀ ω, 0 ≤ Fq ω := fun ω => div_nonneg (hq_pos _).le ENNReal.toReal_nonneg
  have hFq_meas : Measurable Fq :=
    (measurable_of_countable (fun x => qR x / pR x)).comp hX
  have hnull : ∀ x : τ × (ι → Bool), x.1 ∉ C → μX {x} = 0 := by
    intro x hx
    rw [hμX, Measure.map_apply hX (measurableSet_singleton x)]
    apply measure_mono_null _ (ae_iff.1 hTC)
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, X] at hω
    simp only [Set.mem_ofPred_eq]
    rw [show T ω = x.1 from congrArg Prod.fst hω]; exact hx
  have hFq_lint : ∫⁻ ω, ENNReal.ofReal (Fq ω) ∂P ≤ 1 := by
    have : ∫⁻ ω, ENNReal.ofReal (Fq ω) ∂P = ∫⁻ x, ENNReal.ofReal (qR x / pR x) ∂μX := by
      rw [hμX, lintegral_map (measurable_of_countable _) hX]
    rw [this, lintegral_countable']
    refine le_trans (ENNReal.tsum_le_tsum fun x => ?_) hkraftq
    by_cases h0 : μX {x} = 0
    · simp [h0]
    · have hC : x.1 ∈ C := by
        by_contra hc; exact h0 (hnull x hc)
      have hp : 0 < pR x := ENNReal.toReal_pos h0 (measure_ne_top _ _)
      have : μX {x} = ENNReal.ofReal (pR x) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [if_pos hC, this, ← ENNReal.ofReal_mul (div_nonneg (hq_pos x).le hp.le),
        div_mul_cancel₀ _ hp.ne']
  have hFq_int : Integrable Fq P := by
    have := integrable_toReal_of_lintegral_ne_top (μ := P)
      (f := fun ω => ENNReal.ofReal (Fq ω)) (ENNReal.measurable_ofReal.comp hFq_meas).aemeasurable
      (ne_top_of_le_ne_top ENNReal.one_ne_top hFq_lint)
    simpa [ENNReal.toReal_ofReal (hFq_nn _)] using this
  have hFq_le : ∫ ω, Fq ω ∂P ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hFq_nn)
      hFq_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hFq_lint)
  -- pointwise Gibbs inequality
  let L : Ω → ℝ := fun ω => ((len (T ω)).toNat : ℝ)
  have hL_meas : Measurable L := (measurable_of_countable (fun c => ((len c).toNat : ℝ))).comp hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpt : ∀ᵐ ω ∂P, -(L ω * Real.log 2) + Real.log (wR (X ω)) ≤
      -((k : ℝ) * Real.log 2) + Fq ω - 1 := by
    filter_upwards [ae_of_ae_map hX.aemeasurable (GKAux.ae_atom_ne_zero μX)] with ω hω
    have ha := hq_pos (X ω)
    have hb : 0 < pR (X ω) := ENNReal.toReal_pos hω (measure_ne_top _ _)
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    have hqa : Real.log (qR (X ω)) = -(L ω * Real.log 2) + Real.log (wR (X ω)) := by
      simp only [qR, L, X]
      rw [Real.log_mul (by positivity) (hw_pos _).ne', Real.log_pow, one_div, Real.log_inv]
      ring
    have hbk : pR (X ω) ≤ ((2 : ℝ) ^ k)⁻¹ := by
      have h3 : μX {X ω} ≤ ((2 : ℝ≥0∞) ^ k)⁻¹ := by
        rw [hμX, Measure.map_apply hX (measurableSet_singleton _)]
        refine le_trans (measure_mono ?_) (hunif (Ψ ω))
        intro ω' hω'
        simp only [Set.mem_preimage, Set.mem_singleton_iff, X] at hω' ⊢
        exact congrArg Prod.snd hω'
      have := ENNReal.toReal_mono (by simp) h3
      simpa [ENNReal.toReal_inv, ENNReal.toReal_pow] using this
    have hlb : Real.log (pR (X ω)) ≤ -((k : ℝ) * Real.log 2) := by
      calc Real.log (pR (X ω)) ≤ Real.log (((2 : ℝ) ^ k)⁻¹) := Real.log_le_log hb hbk
        _ = -((k : ℝ) * Real.log 2) := by rw [Real.log_inv, Real.log_pow]
    have : Fq ω = qR (X ω) / pR (X ω) := rfl
    linarith
  -- integrate
  set G : Set Ω := {ω | hammingDist (Ψ ω) (g (T ω)) ≤ r} with hG
  have hGm : MeasurableSet G := by
    have : G = X ⁻¹' {x | good x} := rfl
    rw [this]; exact hX ((Set.to_countable _).measurableSet)
  set la : ℝ := Real.log (1 / (2 * B))
  set lb : ℝ := Real.log (1 / (2 * 2 ^ k))
  have hwrite : ∀ ω, Real.log (wR (X ω)) = G.indicator (fun _ => la - lb) ω + lb := by
    intro ω
    by_cases h : ω ∈ G
    · have : good (X ω) := h
      simp only [wR, this, if_true, Set.indicator_of_mem h, la]; ring
    · have : ¬ good (X ω) := h
      simp only [wR, this, if_false, Set.indicator_of_notMem h, lb]; ring
  by_cases hinf : ∫⁻ ω, (len (T ω) : ℝ≥0∞) ∂P = ⊤
  · rw [hinf, top_add]; exact le_top
  have hLle : ∀ ω, ENNReal.ofReal (L ω) ≤ (len (T ω) : ℝ≥0∞) := by
    intro ω
    simp only [L]
    by_cases h : len (T ω) = ⊤
    · rw [h]; simp
    · have hne : len (T ω) ≠ ⊤ := h
      rw [ENNReal.ofReal_natCast]
      conv_rhs => rw [← ENat.natCast_toNat hne]
      simp
  have hL_lint : ∫⁻ ω, ENNReal.ofReal (L ω) ∂P ≤ ∫⁻ ω, (len (T ω) : ℝ≥0∞) ∂P := lintegral_mono hLle
  have hL_int : Integrable L P := by
    have := integrable_toReal_of_lintegral_ne_top (μ := P)
      (f := fun ω => ENNReal.ofReal (L ω)) (ENNReal.measurable_ofReal.comp hL_meas).aemeasurable
      (ne_top_of_le_ne_top hinf hL_lint)
    simpa [L, ENNReal.toReal_ofReal] using this
  have hlhs_int : Integrable (fun ω => -(L ω * Real.log 2) + (G.indicator (fun _ => la - lb) ω + lb)) P :=
    ((hL_int.mul_const _).neg).add (((integrable_const _).indicator hGm).add (integrable_const _))
  have hrhs_int : Integrable (fun ω => -((k : ℝ) * Real.log 2) + Fq ω - 1) P :=
    ((integrable_const _).add hFq_int).sub (integrable_const _)
  have hmono := integral_mono_ae hlhs_int hrhs_int (by
    filter_upwards [hpt] with ω hω
    rw [← hwrite]; exact hω)
  set θ := P.real G with hθ
  set EL := ∫ ω, L ω ∂P
  have e1 : ∫ ω, (-(L ω * Real.log 2) + (G.indicator (fun _ => la - lb) ω + lb)) ∂P =
      -(EL * Real.log 2) + (θ * (la - lb) + lb) := by
    have i1 : Integrable (fun ω => -(L ω * Real.log 2)) P := (hL_int.mul_const _).neg
    have i2 : Integrable (fun ω => G.indicator (fun _ => la - lb) ω + lb) P :=
      ((integrable_const _).indicator hGm).add (integrable_const _)
    rw [integral_add i1 i2, integral_neg, integral_mul_const]
    have i3 : Integrable (fun ω => G.indicator (fun _ => la - lb) ω) P := (integrable_const _).indicator hGm
    rw [integral_add i3 (integrable_const _), integral_const]
    have : ∫ ω, G.indicator (fun _ => la - lb) ω ∂P = θ * (la - lb) := by
      rw [integral_indicator_const _ hGm, smul_eq_mul]
    rw [this]; simp [EL]
  have e2 : ∫ ω, (-((k : ℝ) * Real.log 2) + Fq ω - 1) ∂P = -((k : ℝ) * Real.log 2) + ∫ ω, Fq ω ∂P - 1 := by
    have i1 : Integrable (fun ω => -((k : ℝ) * Real.log 2) + Fq ω) P := (integrable_const _).add hFq_int
    rw [integral_sub i1 (integrable_const _), integral_add (integrable_const _) hFq_int]
    simp
  rw [e1, e2] at hmono
  have hla : la = -(Real.log 2 + Real.log B) := by
    simp only [la]; rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hB0.ne']
  have hlb : lb = -(Real.log 2 + k * Real.log 2) := by
    simp only [lb]; rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  rw [hla, hlb] at hmono
  have hθ0 : 0 ≤ θ := measureReal_nonneg
  have hEL0 : 0 ≤ EL := integral_nonneg fun ω => by positivity
  have key : ((k : ℝ) * Real.log 2 - Real.log B) * θ ≤ (EL + 1) * Real.log 2 := by nlinarith
  have key2 : ((k : ℝ) - Real.logb 2 B) * θ ≤ EL + 1 := by
    rw [Real.logb]
    have : ((k : ℝ) - Real.log B / Real.log 2) * θ * Real.log 2 = ((k : ℝ) * Real.log 2 - Real.log B) * θ := by
      field_simp
    exact le_of_mul_le_mul_right (by rw [this]; exact key) hlog2
  have hθ' : (P {ω | hammingDist (Ψ ω) (g (T ω)) ≤ r}).toReal = θ := rfl
  rw [hθ']
  calc ENNReal.ofReal (((k : ℝ) - Real.logb 2 B) * θ) ≤ ENNReal.ofReal (EL + 1) :=
        ENNReal.ofReal_le_ofReal key2
    _ = ENNReal.ofReal EL + 1 := by rw [ENNReal.ofReal_add hEL0 zero_le_one, ENNReal.ofReal_one]
    _ ≤ ∫⁻ ω, (len (T ω) : ℝ≥0∞) ∂P + 1 := by
        gcongr
        rw [ofReal_integral_eq_lintegral_ofReal hL_int (Filter.Eventually.of_forall fun ω => by positivity)]
        exact hL_lint
