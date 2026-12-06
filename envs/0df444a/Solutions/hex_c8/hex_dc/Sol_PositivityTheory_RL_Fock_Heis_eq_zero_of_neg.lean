-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.eq_zero_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:46.010203+00:00
-- url     : https://prove2.me/submissions/426ab2e7-99ca-4c98-94f2-c71732191901

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_13.hex_e9.Thm_PositivityTheory_RL_Fock_Heis_ccr
import Theorems.hex_4f.hex_68.Thm_PositivityTheory_RL_Fock_Heis_eq_zero_of_ip
import Theorems.hex_1d.hex_89.Thm_PositivityTheory_RL_Fock_Heis_integrable_ip
import Theorems.hex_98.hex_8d.Thm_PositivityTheory_RL_Fock_Heis_ip_self
import Theorems.hex_ac.hex_b5.Thm_PositivityTheory_RL_Fock_Heis_skew
import Theorems.hex_9b.hex_15.Thm_PositivityTheory_RL_Fock_Heis_sum_normSq_pos
import Theorems.hex_49.hex_62.Thm_PositivityTheory_RL_Fock_Heis_sum_self_im
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)
variable [FiniteDimensional ℝ V]
theorem solution {c : L → ℂ} (hc : c ≠ 0) {f : 𝓢(V, ℂ)} (h : H.D (I • c) f = (-I) • H.D c f) : f = 0 := by
  borelize V
  let μ : Measure V := Measure.addHaar
  have h1 := congrArg (fun g : 𝓢(V, ℂ) => ∫ x, star (f x) * g x ∂μ) (H.ccr c (I • c) f)
  simp only [SchwartzMap.add_apply, mul_add] at h1
  rw [integral_add (integrable_ip μ _ _) (integrable_ip μ _ _), H.skew μ c f, H.skew μ (I • c) f, h, sum_self_im] at h1
  have k1 : ∀ (z : ℂ) (g : 𝓢(V, ℂ)), ∫ x, star (g x) * (z • g) x ∂μ = z * ((∫ x, normSq (g x) ∂μ : ℝ) : ℂ) := fun z g => by
    rw [← ip_self, ← integral_const_mul]
    congr 1; funext x; rw [smul_apply, smul_eq_mul]; ring
  have k2 : ∀ (g : 𝓢(V, ℂ)), ∫ x, star (((-I) • g) x) * g x ∂μ = I * ((∫ x, normSq (g x) ∂μ : ℝ) : ℂ) := fun g => by
    rw [← ip_self, ← integral_const_mul]
    congr 1; funext x; simp; ring
  rw [k1, k1, k2] at h1
  refine eq_zero_of_ip μ f ?_
  have hp := sum_normSq_pos hc
  have hn : 0 ≤ ∫ x, normSq (H.D c f x) ∂μ := integral_nonneg fun x => normSq_nonneg _
  have h2 := congrArg im h1
  simp at h2
  have := Real.pi_pos
  by_contra hh
  push Not at hh
  have : 0 < Real.pi * (∑ l, normSq (c l)) * ∫ x, normSq (f x) ∂μ := by positivity
  nlinarith
