-- Prove2me | solution 1 for GlobalTheory.IndTraceZero.not_isSplit_subset_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:18:12.095763+00:00
-- url     : https://prove2.me/submissions/b85629cb-87a7-423b-b834-e3d2769602ac

import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_19.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_88.hex_be.Thm_GlobalTheory_HCChar_continuous_ujMat
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open GlobalTheory.HCChar GlobalTheory.Orb GlobalTheory.FlagLeviGroup
open GlobalTheory GlobalTheory.IndTraceZero
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : GlobalTheory.RealInd.Flag n a}
namespace GlobalTheory.IndTraceZero
theorem _root_.solution (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i) (ha : a ≠ 0) {K : Set (UJ ε)}
    (hK : IsCompact K) (h : ∀ r : ℝ, ∃ t ∈ K, IsSplit ε W (fun _ => r) t) : False := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  let i₀ : Fin (a' + 1) := 0
  have hr : Module.finrank ℂ (W i₀.succ) = j i₀ := by
    rw [hW.2.2.1 i₀, show i₀.castSucc = 0 from rfl, hW.1, finrank_bot, zero_add]
  have hne : W i₀.succ ≠ ⊥ := fun e => by
    have := hj i₀
    rw [e, finrank_bot] at hr
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hc : Continuous fun g : UJ ε => uMat g *ᵥ y :=
    (continuous_ujMat (ε := ε)).matrix_mulVec continuous_const
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
  obtain ⟨t, htK, ht⟩ := h (C / ‖y‖)
  have h1 := ht.2.1 i₀ y hy
  rw [show i₀.castSucc = 0 from rfl, hW.1, Submodule.mem_bot, sub_eq_zero] at h1
  have h2 := hC t htK
  rw [h1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
  have h3 := Real.add_one_le_exp (C / ‖y‖)
  have h4 : (C / ‖y‖ + 1) * ‖y‖ ≤ C := (mul_le_mul_of_nonneg_right h3 hyn.le).trans h2
  rw [add_mul, div_mul_cancel₀ _ hyn.ne', one_mul] at h4
  linarith
end GlobalTheory.IndTraceZero
