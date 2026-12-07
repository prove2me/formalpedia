-- Prove2me | solution 1 for GlobalTheory.SlopeEigen.deg_le_of_mono_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:48.486307+00:00
-- url     : https://prove2.me/submissions/131fc22c-91ad-4630-b18f-feff22984e47

import Mathlib
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FrobeniusTwistEigen
import Definitions.hex_71.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfScaledAlongPerm
import Definitions.hex_ba.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVBAndClsDetOfShortExact
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Definitions.hex_14.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneSubbundleSplitAtPoints
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Theorems.hex_61.hex_78.Thm_GlobalTheory_SlopeEigen_deg_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_ba.hex_fa.Thm_GlobalTheory_IsArithVar_isNoetherian
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_1b.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_deg_le
import Theorems.hex_7f.hex_6a.Thm_GlobalTheory_VB_IsProjCurve_deg_cokernel
import Theorems.hex_7b.hex_f6.Thm_GlobalTheory_VB_IsProjCurve_deg_le_deg_sat
import Theorems.hex_82.hex_71.Thm_GlobalTheory_VB_IsProjCurve_isNoetherian
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_VB_IsProperCurve_isNoetherian
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_0b.hex_16.Thm_GlobalTheory_VB_IsVB_isIso_toBidual_of_local_frames
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_5b.hex_80.Thm_P2M_GlobalTheory_VB_isVB_of_isTorsionFree_and_isSubbundle_sat__55a2c806041e
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistEigen
open GlobalTheory.QCoh (IsFiniteQC stalkLinear)
open GlobalTheory GlobalTheory.SlopeEigen
variable {k : Type} [Field k] {C : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
namespace GlobalTheory.SlopeEigen
theorem _root_.solution [Infinite k] (hC : IsSmoothProjCurve k C) {L K : C.Modules} {g : ℕ}
    (hL : IsVB L g) {P : ℤ} (hP : IsMaxSubDeg k L P) (j : K ⟶ dual L) [Mono j] [IsFiniteQC K] :
    deg k K ≤ -deg k L + P := by
  have hC' := hC.toIsProjCurve
  have := hC'.isNoetherian
  have := hL.dual.isFiniteQC
  have := hL.isIso_toBidual_of_local_frames
  obtain ⟨s, hQ⟩ := ((isVB_of_isTorsionFree_and_isSubbundle_satι k C hC).2 _ _ j).isVB_cokernel
  have := hQ.dual.isFiniteQC
  have h₁ := hC'.deg_le_deg_sat j
  have h₂ := hC'.deg_cokernel (satι j)
  have h₃ := hP.deg_le (dualMap (cokernel.π (satι j)) ≫ inv (cartierDualToBidual L))
  rw [deg_dual hC hQ] at h₃
  rw [deg_dual hC hL] at h₂
  omega
end GlobalTheory.SlopeEigen
