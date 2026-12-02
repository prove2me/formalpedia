-- Prove2me | solution 1 for DynPrincipalAgent.HJB.prop_2_8_extension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:07.571679+00:00
-- url     : https://prove2.me/submissions/a6a25723-8b91-4711-8a97-b8980a420368

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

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



open MeasureTheory Set Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q28c

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

/-- Proof of Proposition 2.8, Case 2: the deterministic extension of the contract by `η = C₀`, `Z = 0`
on `[a, a + δ]`, started from `y + δ'` with `δ' = ρ(δ) + Λ₀ δ`, stays above the reservation `R`. -/
theorem ext_above_R (hM : M.A22) (h27 : M.A27) (θ : Θ) {a δ y : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    (haT : a + δ ≤ M.T) (hy : M.R θ (a + δ) ≤ y) :
    ∀ s ∈ Icc a (a + δ),
      M.R θ s ≤ y + (M.ρ δ + M.Λ₀ * δ) + ∫ r in s..(a + δ), M.f θ r M.C₀ := by
  intro s hs
  have hs0 : 0 ≤ s := ha.trans hs.1
  have hi := LB.fC_ii M hM θ hs0 hs.2 haT
  have lo : (∫ r in s..(a + δ), -M.Λ₀) ≤ ∫ r in s..(a + δ), M.f θ r M.C₀ :=
    intervalIntegral.integral_mono_on hs.2 intervalIntegrable_const hi fun r hr =>
      (LB.fC_bounds M hM θ ⟨hs0.trans hr.1, hr.2.trans haT⟩).1
  simp only [intervalIntegral.integral_const, smul_eq_mul] at lo
  -- `|R_s - R_{a+δ}| ≤ ρ(a + δ - s) ≤ ρ(δ)`
  have hR := h27.R_unif θ s ⟨hs0, hs.2.trans haT⟩ (a + δ) ⟨by linarith, haT⟩
  have habs : |s - (a + δ)| = a + δ - s := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]
  rw [habs] at hR
  have hρ : M.ρ (a + δ - s) ≤ M.ρ δ :=
    hM.modulus.mono (show (0:ℝ) ≤ a + δ - s by linarith [hs.2]) hδ (by linarith [hs.1])
  have hR' := (abs_le.1 hR).2
  have hΛ := LB.Λ_pos M hM
  have hl : M.Λ₀ * (a + δ - s) ≤ M.Λ₀ * δ := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hΛ.le
  nlinarith

/-- Proof of Proposition 2.8, end of Cases 1 and 2: with `δ' = ρ(δ) + Λ₀ δ`,
`√δ' + δ' + C₀ δ ≤ C √ρ(δ)` for `0 ≤ δ ≤ T`. -/
theorem rate (hM : M.A22) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ M.T →
    Real.sqrt (M.ρ δ + M.Λ₀ * δ) + (M.ρ δ + M.Λ₀ * δ) + M.C₀ * δ ≤ C * Real.sqrt (M.ρ δ) := by
  have hΛ := LB.Λ_pos M hM
  have hT0 := hM.T_pos
  have hC0 := hM.C₀_pos
  set P := M.ρ M.T with hP
  have hP0 : 0 ≤ P := le_trans hT0.le (hM.modulus.ge_self _ hT0.le)
  set k := 1 + M.Λ₀ with hk
  have hk0 : 0 < k := by positivity
  refine ⟨Real.sqrt k + Real.sqrt (k * P) * Real.sqrt k + M.C₀ * Real.sqrt P + 1, by positivity, ?_⟩
  intro δ hδ hδT
  have hρδ : δ ≤ M.ρ δ := hM.modulus.ge_self δ hδ
  have hρ0 : 0 ≤ M.ρ δ := hδ.trans hρδ
  have hρP : M.ρ δ ≤ P := hM.modulus.mono hδ hT0.le hδT
  set q := Real.sqrt (M.ρ δ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = M.ρ δ := Real.mul_self_sqrt hρ0
  -- `δ' ≤ k ρ(δ)`
  have hd : M.ρ δ + M.Λ₀ * δ ≤ k * M.ρ δ := by
    rw [hk]; nlinarith
  have hd0 : 0 ≤ M.ρ δ + M.Λ₀ * δ := by positivity
  -- `√δ' ≤ √k q`
  have h1 : Real.sqrt (M.ρ δ + M.Λ₀ * δ) ≤ Real.sqrt k * q := by
    rw [hq, ← Real.sqrt_mul hk0.le]; exact Real.sqrt_le_sqrt hd
  -- `δ' ≤ √(kP) √k q`, since `ρ(δ) = q² ≤ q √P`
  have hqP : q ≤ Real.sqrt P := Real.sqrt_le_sqrt hρP
  have h2 : M.ρ δ + M.Λ₀ * δ ≤ Real.sqrt (k * P) * Real.sqrt k * q := by
    have e : Real.sqrt (k * P) * Real.sqrt k = k * Real.sqrt P := by
      rw [Real.sqrt_mul hk0.le, mul_comm (Real.sqrt k), mul_assoc, Real.mul_self_sqrt hk0.le,
        mul_comm]
    rw [e]
    calc M.ρ δ + M.Λ₀ * δ ≤ k * M.ρ δ := hd
      _ = k * (q * q) := by rw [hqq]
      _ ≤ k * (Real.sqrt P * q) := by gcongr
      _ = k * Real.sqrt P * q := by ring
  -- `C₀ δ ≤ C₀ √P q`
  have h3 : M.C₀ * δ ≤ M.C₀ * Real.sqrt P * q := by
    have : δ ≤ Real.sqrt P * q := by
      calc δ ≤ M.ρ δ := hρδ
        _ = q * q := hqq.symm
        _ ≤ Real.sqrt P * q := by gcongr
    calc M.C₀ * δ ≤ M.C₀ * (Real.sqrt P * q) := by gcongr
      _ = _ := by ring
  nlinarith

end Q28c
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (h27 : M.A27) (θ : Θ)
    {a δ y : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (haT : a + δ ≤ M.T) (hy : M.R θ (a + δ) ≤ y) :
    ∀ s ∈ Icc a (a + δ),
      M.R θ s ≤ y + (M.ρ δ + M.Λ₀ * δ) + ∫ r in s..(a + δ), M.f θ r M.C₀ :=
  DynPrincipalAgent.HJB.Q28c.ext_above_R M hM h27 θ ha hδ haT hy
