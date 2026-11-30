-- Prove2me | solution 1 for GlobalTheory.T.diamond_diag_mul_eq_mul_upperTriangular_of_not_dvd_lowerLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:26:18.524228+00:00
-- url     : https://prove2.me/submissions/0c219993-c3e8-40e4-a3c3-2ef72dfc5c4c

import Mathlib
import Definitions.hex_28.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerL
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_82.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondDiagMulEqMulUpperTriangularOfNotDvdLowerLStatement
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_HkInvFin_sigma_dg_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l q : ℕ) (σ γ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → γ ∈ GlobalTheory.Hk.lev N l → ¬ (q : ℤ) ∣ mat γ 1 0 → ∃ j' < q, ∃ γ' ∈ GlobalTheory.Hk.lev N l, mat σ * dg q 1 * mat γ = mat γ' * !![(1 : ℤ), (j' : ℤ); 0, (q : ℤ)] := by
  first | exact @GlobalTheory.HkInvFin.sigma_dg_mul_eq | exact GlobalTheory.HkInvFin.sigma_dg_mul_eq | (intros; apply GlobalTheory.HkInvFin.sigma_dg_mul_eq <;> assumption)
end _root_.GlobalTheory.T
