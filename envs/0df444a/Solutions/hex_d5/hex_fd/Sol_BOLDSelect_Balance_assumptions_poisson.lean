-- Prove2me | solution 1 for BOLDSelect.Balance.assumptions_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T04:35:55.553633+00:00
-- url     : https://prove2.me/submissions/d7928187-898b-4a4d-9558-cc162859360f

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- `u log(u/θ) - u + θ ≥ (√u - √θ)^2` -/
lemma poiφ_ge (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    (Real.sqrt u - Real.sqrt θ) ^ 2 ≤ u * Real.log (u / θ) - u + θ := by
  have hsu := Real.sqrt_pos.2 hu
  have hsθ := Real.sqrt_pos.2 hθ
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hθ2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  set s := Real.sqrt θ / Real.sqrt u with hs
  have hs0 : 0 < s := div_pos hsθ hsu
  have hlog : Real.log (u / θ) = -2 * Real.log s := by
    have : u / θ = (s ^ 2)⁻¹ := by
      rw [hs, div_pow, hu2, hθ2, inv_div]
    rw [this, Real.log_inv, Real.log_pow]; push_cast; ring
  have h1 := Real.log_le_sub_one_of_pos hs0
  have hus : u * s = Real.sqrt u * Real.sqrt θ := by
    rw [hs, mul_div_assoc', div_eq_iff hsu.ne']
    nth_rewrite 1 [← hu2]; ring
  rw [hlog]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

/-- `u log(u/θ) - u + θ ≤ (u - θ)^2 / θ` -/
lemma poiφ_le (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    u * Real.log (u / θ) - u + θ ≤ (u - θ) ^ 2 / θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hθ)
  have e : (u - θ) ^ 2 / θ = u * (u / θ - 1) - u + θ := by field_simp; ring
  rw [e]; nlinarith [mul_le_mul_of_nonneg_left h hu.le]

lemma poiφ_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε ^ 2 / (9 * B)) B ≤ u * Real.log (u / θ) - u + θ := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  refine le_trans ?_ (poiφ_ge u θ hu hθ)
  have hsu := Real.sqrt_pos.2 hu
  have hsθ := Real.sqrt_pos.2 hθ
  have hsB := Real.sqrt_pos.2 hB
  have hu2 : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have hθ2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  have hB2 : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hθB' : Real.sqrt θ ≤ Real.sqrt B := Real.sqrt_le_sqrt hθB
  by_cases h4 : u ≤ 4 * B
  · refine le_trans (min_le_left _ _) ?_
    have hu' : Real.sqrt u ≤ 2 * Real.sqrt B := by
      rw [show 2 * Real.sqrt B = Real.sqrt (4 * B) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4
    have hsum : (Real.sqrt u + Real.sqrt θ) ^ 2 ≤ 9 * B := by nlinarith
    have hprod : (Real.sqrt u - Real.sqrt θ) ^ 2 * (Real.sqrt u + Real.sqrt θ) ^ 2 = (u - θ) ^ 2 := by
      rw [← mul_pow]; congr 1; nlinarith
    have hε2 : ε ^ 2 ≤ (u - θ) ^ 2 := by
      rw [← sq_abs (u - θ)]; exact pow_le_pow_left₀ hε0.le hε.le 2
    rw [div_le_iff₀ (by positivity)]
    have : (Real.sqrt u - Real.sqrt θ) ^ 2 * (Real.sqrt u + Real.sqrt θ) ^ 2 ≤
        (Real.sqrt u - Real.sqrt θ) ^ 2 * (9 * B) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    linarith
  · refine le_trans (min_le_right _ _) ?_
    push Not at h4
    have hu' : 2 * Real.sqrt B ≤ Real.sqrt u := by
      rw [show 2 * Real.sqrt B = Real.sqrt (4 * B) by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h4.le
    nlinarith

lemma poiD_lower (u θ ε B : ℝ) (hu : 0 < u) (hθ : 0 < θ) (hθB : θ ≤ B) (hε0 : 0 < ε)
    (hε : ε < |u - θ|) : min (ε / (2 * B)) (1 / 2) ≤ |Real.log (u / θ)| := by
  have hB : 0 < B := lt_of_lt_of_le hθ hθB
  rcases lt_or_ge θ u with h | h
  · -- `log (u/θ) ≥ 1 - θ/u = (u - θ)/u`
    have h1 := Real.log_le_sub_one_of_pos (div_pos hθ hu)
    rw [Real.log_div hθ.ne' hu.ne'] at h1
    have hpos : 0 ≤ Real.log (u / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ]; linarith)
    rw [abs_of_nonneg hpos, Real.log_div hu.ne' hθ.ne']
    have hab : |u - θ| = u - θ := abs_of_pos (by linarith)
    rw [hab] at hε
    have e : θ / u - 1 = -((u - θ) / u) := by field_simp; ring
    rw [e] at h1
    by_cases h2 : u ≤ 2 * B
    · refine le_trans (min_le_left _ _) ?_
      have : ε / (2 * B) ≤ (u - θ) / u := by
        rw [div_le_div_iff₀ (by positivity) hu]; nlinarith
      linarith
    · refine le_trans (min_le_right _ _) ?_
      have : 1 / 2 ≤ (u - θ) / u := by
        rw [div_le_div_iff₀ (by norm_num) hu]; linarith
      linarith
  · -- `log (θ/u) ≥ 1 - u/θ = (θ - u)/θ`
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hθ)
    have hneg : Real.log (u / θ) ≤ 0 := Real.log_nonpos (by positivity) (by rw [div_le_one hθ]; exact h)
    rw [abs_of_nonpos hneg]
    have hab : |u - θ| = θ - u := by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
    rw [hab] at hε
    have h2 := Real.log_le_sub_one_of_pos (div_pos hθ hu)
    rw [Real.log_div hθ.ne' hu.ne'] at h2
    rw [Real.log_div hu.ne' hθ.ne']
    have h3 : 1 - u / θ ≤ Real.log θ - Real.log u := by
      have := Real.log_le_sub_one_of_pos (div_pos hu hθ)
      rw [Real.log_div hu.ne' hθ.ne'] at this; linarith
    have e : 1 - u / θ = (θ - u) / θ := by field_simp
    rw [e] at h3
    refine le_trans (min_le_left _ _) ?_
    have : ε / (2 * B) ≤ (θ - u) / θ := by
      rw [div_le_div_iff₀ (by positivity) hθ]; nlinarith
    linarith

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]

lemma pf_rateI_zero (x : Fin M) (θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x 0 θ = ((θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x 0 θ hθ, if_neg (lt_irrefl 0), if_pos rfl]

lemma pf_rateI_neg (x : Fin M) (u θ : ℝ) (hu : u < 0) (hθ : 0 < θ) :
    rateI Fam x u θ = ⊤ := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_neg (not_lt.2 hu.le), if_neg hu.ne]

lemma pf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma pf_effDom (x : Fin M) : effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  apply Subset.antisymm
  · intro p hp
    have hS : {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
    have hp' : rateI Fam x p.1 p.2 ≠ ⊤ := mem_of_mem_nhds hS
    by_cases hθ : 0 < p.2
    · refine ⟨?_, hθ⟩
      by_contra hu
      push Not at hu
      have hcont : Continuous (fun t : ℝ => (p.1 - t, p.2)) := by fun_prop
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1 - t, p.2) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
        apply hcont.continuousAt.preimage_mem_nhds
        simpa using hS
      obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
      have ht0' : 0 < t := ht0
      exact ht (pf_rateI_neg Fam hFam x (p.1 - t) p.2 (by linarith) hθ)
    · exfalso
      by_cases hne : p.1 = p.2
      · have hcont : Continuous (fun t : ℝ => (p.1, p.2 - t)) := by fun_prop
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (p.1, p.2 - t) ∈ {q : ℝ × ℝ | rateI Fam x q.1 q.2 ≠ ⊤} := by
          apply hcont.continuousAt.preimage_mem_nhds
          simpa using hS
        obtain ⟨t, ht, ht0⟩ := (hev.filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>] 0)).exists
        have ht0' : 0 < t := ht0
        exact ht (pf_rateI_top_θ Fam hFam x p.1 (p.2 - t) (by linarith [not_lt.1 hθ])
          (by rw [hne]; linarith))
      · exact hp' (pf_rateI_top_θ Fam hFam x p.1 p.2 (not_lt.1 hθ) hne)
  · intro p hp
    have hO : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    refine interior_mono ?_ (hO.interior_eq.symm ▸ hp)
    intro q hq
    rw [Set.mem_ofPred_eq, pf_rateI_pos Fam hFam x q.1 q.2 hq.1 hq.2]
    exact EReal.coe_ne_top _

lemma pf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = Real.log (u / θ) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => v * (Real.log v - Real.log θ) - v + θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe, Real.log_div hv.ne' hθ.ne']
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v * (Real.log v - Real.log θ) - v + θ)
      (1 * (Real.log u - Real.log θ) + u * u⁻¹ - 1) u := by
    have h1 : HasDerivAt (fun v => Real.log v - Real.log θ) u⁻¹ u :=
      (Real.hasDerivAt_log hu.ne').sub_const _
    exact (((hasDerivAt_id u).mul h1).sub (hasDerivAt_id u)).add_const θ
  rw [hd.deriv, Real.log_div hu.ne' hθ.ne', mul_inv_cancel₀ hu.ne']
  ring

lemma pf_rateD_hasDeriv (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    HasDerivAt (fun v => rateD Fam x v θ) (1 / u) u := by
  have hloc : (fun v => rateD Fam x v θ) =ᶠ[𝓝 u] fun v => Real.log v - Real.log θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateD Fam hFam x v θ hv hθ, Real.log_div hv.ne' hθ.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hloc
  rw [one_div]
  exact (Real.hasDerivAt_log hu.ne').sub_const _

end family

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (a b : Fin M → ℝ) (ha : ∀ x, 0 < a x) (hab : ∀ x, a x ≤ b x) :
    (∀ x θ, IsProbabilityMeasure (Fam x θ)) ∧
    Assumption1 Fam a b ∧ Assumption2 Fam a b ∧ Assumption3 Fam ∧
    (∀ x, ∃ D2 : ℝ → ℝ → ℝ,
      (∀ θ u, (u, θ) ∈ effDom Fam x →
        HasDerivAt (fun v => rateD Fam x v θ) (D2 u θ) u ∧ 0 < D2 u θ) ∧
      ∀ q ∈ Ioi (0 : ℝ), ContinuousAt (fun p : ℝ × ℝ => D2 p.1 p.2) (q, q)) := by
  have hED : ∀ x, effDom Fam x = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := pf_effDom Fam hFam
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x θ
    rw [hFam]
    split_ifs
    · infer_instance
    · infer_instance
  · -- Assumption 1
    intro x ε hε
    set B := b x
    set A := a x
    have hA : 0 < A := ha x
    have hB : 0 < B := lt_of_lt_of_le hA (hab x)
    set m1 := min (ε ^ 2 / (9 * B)) B
    set m2 := min (ε / (2 * B)) (1 / 2)
    have hm1 : 0 < m1 := lt_min (by positivity) hB
    have hm2 : 0 < m2 := lt_min (by positivity) (by norm_num)
    refine ⟨min (min m1 m2) A, lt_min (lt_min hm1 hm2) hA, ?_⟩
    intro θ hθ u hu
    have hθ0 : 0 < θ := lt_of_lt_of_le hA hθ.1
    constructor
    · rcases lt_trichotomy u 0 with hu0 | hu0 | hu0
      · rw [pf_rateI_neg Fam hFam x u θ hu0 hθ0]; exact le_top
      · rw [hu0, pf_rateI_zero Fam hFam x θ hθ0, EReal.coe_le_coe_iff]
        exact (min_le_right _ _).trans hθ.1
      · rw [pf_rateI_pos Fam hFam x u θ hu0 hθ0, EReal.coe_le_coe_iff]
        exact ((min_le_left _ _).trans (min_le_left _ _)).trans
          (poiφ_lower u θ ε B hu0 hθ0 hθ.2 hε hu)
    · intro hd
      rw [hED x] at hd
      rw [pf_rateD Fam hFam x u θ hd.1 hθ0]
      exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        (poiD_lower u θ ε B hd.1 hθ0 hθ.2 hε hu)
  · -- Assumption 2
    intro x
    refine ⟨fun θ _ u hd => ?_, fun ε hε => ?_⟩
    · rw [hED x] at hd
      obtain ⟨hu, hθ⟩ := hd
      have hO : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} ∈ 𝓝 (u, θ) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hu, hθ⟩
      have c1 : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (u, θ) :=
        continuousAt_fst.div continuousAt_snd hθ.ne'
      have c2 : ContinuousAt (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) (u, θ) :=
        c1.log (div_pos hu hθ).ne'
      constructor
      · have hev : (fun p : ℝ × ℝ =>
            ((p.1 * Real.log (p.1 / p.2) - p.1 + p.2 : ℝ) : EReal)) =ᶠ[𝓝 (u, θ)]
            (fun p : ℝ × ℝ => rateI Fam x p.1 p.2) := by
          filter_upwards [hO] with p hp
          rw [pf_rateI_pos Fam hFam x p.1 p.2 hp.1 hp.2]
        refine ContinuousAt.congr ?_ hev
        apply continuous_coe_real_ereal.continuousAt.comp
        exact ((continuousAt_fst.mul c2).sub continuousAt_fst).add continuousAt_snd
      · have hev : (fun p : ℝ × ℝ => Real.log (p.1 / p.2)) =ᶠ[𝓝 (u, θ)]
            (fun p : ℝ × ℝ => rateD Fam x p.1 p.2) := by
          filter_upwards [hO] with p hp
          rw [pf_rateD Fam hFam x p.1 p.2 hp.1 hp.2]
        exact ContinuousAt.congr c2 hev
    · set A := a x
      have hA : 0 < A := ha x
      refine ⟨min (A / 2) (min ε (A * ε / 4)), by positivity, ?_⟩
      intro θ hθ u hu
      have hθA : A ≤ θ := hθ.1
      have hθ0 : 0 < θ := lt_of_lt_of_le hA hθA
      have hδ1 : |u - θ| < A / 2 := lt_of_lt_of_le hu (min_le_left _ _)
      have hδ2 : |u - θ| < ε := lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_left _ _))
      have hδ3 : |u - θ| < A * ε / 4 :=
        lt_of_lt_of_le hu ((min_le_right _ _).trans (min_le_right _ _))
      have hu' := abs_lt.1 hδ1
      have huA : A / 2 < u := by linarith
      have hu0 : 0 < u := by linarith
      constructor
      · rw [pf_rateI_pos Fam hFam x u θ hu0 hθ0, EReal.coe_lt_coe_iff]
        refine lt_of_le_of_lt (poiφ_le u θ hu0 hθ0) ?_
        rw [div_lt_iff₀ hθ0]
        have h1 : (u - θ) ^ 2 ≤ |u - θ| * (A / 2) := by
          rw [← sq_abs]; nlinarith [abs_nonneg (u - θ)]
        have h2 : |u - θ| * (A / 2) ≤ ε * (A / 2) :=
          mul_le_mul_of_nonneg_right hδ2.le (by positivity)
        nlinarith
      · rw [pf_rateD Fam hFam x u θ hu0 hθ0]
        rcases le_total θ u with h | h
        · have hpos : 0 ≤ Real.log (u / θ) := Real.log_nonneg (by rw [le_div_iff₀ hθ0]; linarith)
          rw [abs_of_nonneg hpos]
          have hl := Real.log_le_sub_one_of_pos (div_pos hu0 hθ0)
          have e : u / θ - 1 = (u - θ) / θ := by field_simp
          rw [e] at hl
          have : (u - θ) / θ ≤ |u - θ| / A := by
            rw [abs_of_nonneg (by linarith)]
            exact div_le_div_of_nonneg_left (by linarith) hA hθA
          have : |u - θ| / A < ε := by
            rw [div_lt_iff₀ hA]; nlinarith
          linarith
        · have hneg : Real.log (u / θ) ≤ 0 :=
            Real.log_nonpos (by positivity) (by rw [div_le_one hθ0]; exact h)
          rw [abs_of_nonpos hneg]
          have hl := Real.log_le_sub_one_of_pos (div_pos hθ0 hu0)
          rw [Real.log_div hθ0.ne' hu0.ne'] at hl
          rw [Real.log_div hu0.ne' hθ0.ne']
          have e : θ / u - 1 = (θ - u) / u := by field_simp
          rw [e] at hl
          have : (θ - u) / u ≤ |u - θ| / (A / 2) := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            exact div_le_div_of_nonneg_left (by linarith) (by positivity) huA.le
          have : |u - θ| / (A / 2) < ε := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          linarith
  · -- Assumption 3
    intro x y
    refine ⟨1, one_pos, fun u θ _ hx hy => ?_⟩
    rw [hED x] at hx
    rw [pf_rateD Fam hFam x u θ hx.1 hx.2, pf_rateD Fam hFam y θ u hx.2 hx.1, one_mul,
      Real.log_div hx.1.ne' hx.2.ne', Real.log_div hx.2.ne' hx.1.ne', abs_sub_comm]
  · -- curvature
    intro x
    refine ⟨fun u _ => 1 / u, fun θ u hd => ?_, fun q hq => ?_⟩
    · rw [hED x] at hd
      exact ⟨pf_rateD_hasDeriv Fam hFam x u θ hd.1 hd.2, by have := hd.1; positivity⟩
    · have hq' : (0:ℝ) < q := hq
      exact continuousAt_const.div continuousAt_fst (by simp; exact hq'.ne')
