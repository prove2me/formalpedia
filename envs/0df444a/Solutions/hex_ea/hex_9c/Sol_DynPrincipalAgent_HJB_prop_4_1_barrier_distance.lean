-- Prove2me | solution 1 for DynPrincipalAgent.HJB.prop_4_1_barrier_distance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:34:41.224499+00:00
-- url     : https://prove2.me/submissions/ff40350e-e7a4-4f0b-97e0-f6f4e0be992c

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false

namespace LB

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma fC_meas (hM : M.A22) (θ : Θ) : Measurable (fun s => M.f θ s M.C₀) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma fC_bounds (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) :
    -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) := by
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  refine ⟨h2, ?_⟩
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  linarith

lemma fC_ii (hM : M.A22) (θ : Θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    IntervalIntegrable (fun s => M.f θ s M.C₀) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (fC_meas M hM θ).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have := fC_bounds M hM θ ⟨le_trans ha hr.1, le_trans hr.2 hb⟩
  have hp : 0 < 1 / M.Λ₀ := by have := Λ_pos M hM; positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]

lemma Lbar_sub (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    M.Lbar θ t - M.Lbar θ s = -∫ r in s..t, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [← intervalIntegral.integral_add_adjacent_intervals (fC_ii M hM θ hs hst ht)
    (fC_ii M hM θ (le_trans hs hst) ht le_rfl)]
  ring

theorem Lbar_bilip (hM : M.A22) (θ : Θ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by
  rw [Lbar_sub M hM θ hs hst ht]
  have hi := fC_ii M hM θ hs hst ht
  have hb : ∀ r ∈ Icc s t, -M.Λ₀ ≤ M.f θ r M.C₀ ∧ M.f θ r M.C₀ ≤ -(1 / M.Λ₀) :=
    fun r hr => fC_bounds M hM θ ⟨le_trans hs hr.1, le_trans hr.2 ht⟩
  have up : (∫ r in s..t, M.f θ r M.C₀) ≤ ∫ r in s..t, -(1 / M.Λ₀) :=
    intervalIntegral.integral_mono_on hst hi intervalIntegrable_const fun r hr => (hb r hr).2
  have lo : (∫ r in s..t, -M.Λ₀) ≤ ∫ r in s..t, M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hi fun r hr => (hb r hr).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at up lo
  constructor
  · have : (t - s) / M.Λ₀ = (t - s) * (1 / M.Λ₀) := by ring
    linarith
  · linarith

end LB
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q41a

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- Pointwise: `f(θ; r, η) + H(θ; r, z) ≤ z I^h(θ; r, z)` for `η ≤ C₀`. -/
lemma drift_le (hM : M.A22) (θ : Θ) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) {e : ℝ} (he : e ≤ M.C₀)
    (z : ℝ) : M.f θ r e + M.H θ r z ≤ z * M.Ih θ r z := by
  have h1 := hM.f_le θ r hr e he
  have h2 := hM.h_nonneg θ r hr (M.Ih θ r z)
  have hΛ := LB.Λ_pos M hM
  have : -1 / M.Λ₀ < 0 := by rw [neg_div]; exact neg_neg_of_pos (by positivity)
  unfold Model.H
  linarith

/-- Proof of Proposition 4.1 (p. 21): since `f < 0` and `H̃ ≤ 0`, the distance of the forward process to
the lower barrier is bounded below by its start, the martingale part under `ℙ^{θ,Z}`, and the
Lipschitz drift of the barrier:
`𝒳_s − L̲^θ_s ≥ x − L̲^θ_t + (J_s − J_t − ∫_t^s Z_r I^h(θ; r, Z_r) dr) − Λ₁ (s − t)`. -/
theorem fwd_lower {Ω : Type} (hM : M.A22) (h31 : M.A31) (θ : Θ) (t s : ℝ≥0) (hts : t ≤ s)
    (hsT : s ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hz : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    x - M.Lund θ t + (J s ω - J t ω - ∫ r in Icc (t : ℝ) s, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
        - M.Λ₁ * ((s : ℝ) - t) ≤
      M.fwd θ t x η Z J s ω - M.Lund θ s := by
  have hts' : (t : ℝ) ≤ s := by exact_mod_cast hts
  have hsT' : (s : ℝ) ≤ M.T := by exact_mod_cast hsT
  have hint : (∫ r in Icc (t : ℝ) s, M.drift θ η Z ω r) ≤
      ∫ r in Icc (t : ℝ) s, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω) := by
    refine setIntegral_mono_on hd hz measurableSet_Icc fun r hr => ?_
    have hr0 : r ∈ Icc (0:ℝ) M.T := ⟨(NNReal.coe_nonneg t).trans hr.1, hr.2.trans hsT'⟩
    have htr : t ≤ r.toNNReal := (Real.le_toNNReal_iff_coe_le hr0.1).2 hr.1
    have hrs : r.toNNReal ≤ s := by
      rw [← Real.toNNReal_coe (r := s)]; exact Real.toNNReal_le_toNNReal hr.2
    exact drift_le M hM θ hr0 (hη _ htr hrs) _
  have hL := h31.Lund_lip θ t ⟨NNReal.coe_nonneg t, hts'.trans hsT'⟩ s
    ⟨NNReal.coe_nonneg s, hsT'⟩
  rw [abs_sub_comm (t : ℝ) s, abs_of_nonneg (sub_nonneg.2 hts')] at hL
  have hL' := (abs_le.1 hL).1
  unfold Model.fwd
  linarith

end Q41a
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} (hM : M.A22) (h31 : M.A31)
    (θ : Θ) (t s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hz : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    x - M.Lund θ t + (J s ω - J t ω - ∫ r in Icc (t : ℝ) s, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
        - M.Λ₁ * ((s : ℝ) - t) ≤
      M.fwd θ t x η Z J s ω - M.Lund θ s :=
  DynPrincipalAgent.HJB.Q41a.fwd_lower M hM h31 θ t s hts hsT x η Z J ω hη hd hz
