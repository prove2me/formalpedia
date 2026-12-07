-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.mem_minParOne_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:37:41.663784+00:00
-- url     : https://prove2.me/submissions/0a40c1d4-6233-46cb-88c1-d7c7d36b5351

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_f9.hex_8f.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_blk_bt
import Theorems.hex_23.hex_28.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_ext_cols
import Theorems.hex_71.hex_19.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mul_blk
import Theorems.hex_4a.hex_e6.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mul_hd
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mul_tl
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
import Theorems.hex_7b.hex_53.Thm_PositivityTheory_ThKEst_Sieg_yx_eq_one
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open PositivityTheory.ThKEst (rId)
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero' yx_eq_one)
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
variable (h : Fr (sigR (AF F) σ) (JR (F := F) (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)))
namespace GlobalTheory.CompanionTheory.RedCov.Levi
theorem _root_.solution {p : GAd σ J} {u : (AF F ⊗[F] E)ˣ} (hu : GlobalTheory.Doubling.absE F E u = 1)
    {c : Matrix (Fin 1) (Fin r) (AF F ⊗[F] E)} {B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E)} (hB : B.BlockTriangular id)
    (hdg : ∀ i, ∃ v : (AF F ⊗[F] E)ˣ, B i i = v ∧ GlobalTheory.Doubling.absE F E v = 1)
    (e1 : (matHom _ σ J p).1 * adMat F (hd X) = (u : AF F ⊗[F] E) • adMat F (hd X))
    (e2 : (matHom _ σ J p).1 * adMat F (tl X) = adMat F (hd X) * c + adMat F (tl X) * B) :
    p ∈ minParOne σ J X := by
  refine ⟨blk u c B, blk_bt hB, ?_, fun i => ?_⟩
  · refine ext_cols ?_ ?_
    · rw [(mul_blk _ _ _ _).1, mul_hd]
      exact e1
    · rw [(mul_blk _ _ _ _).2, mul_tl]
      exact e2
  · induction i using Fin.cases with
    | zero => exact ⟨u, rfl, hu⟩
    | succ i => exact hdg i
end GlobalTheory.CompanionTheory.RedCov.Levi
