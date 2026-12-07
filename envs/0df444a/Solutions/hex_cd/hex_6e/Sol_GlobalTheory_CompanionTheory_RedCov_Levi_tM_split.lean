-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.tM_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:36:08.606485+00:00
-- url     : https://prove2.me/submissions/c2cc92d3-7371-4a39-b246-0e655a0bf807

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_85.hex_fe.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_mul_diag_mul
import Theorems.hex_5c.hex_52.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_cT_sub_row
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add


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
open PositivityTheory.ThKEst.Sieg (rId_add rId_zero')
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n m r : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {J' : Matrix (Fin m) (Fin m) E} {P : Matrix (Fin n) (Fin m) E}
  {Q : Matrix (Fin m) (Fin n) E} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
namespace GlobalTheory.CompanionTheory.RedCov.Levi
theorem _root_.solution (U V : Matrix (Fin n) (Fin (r + 1)) E) (u : Fin (r + 1) → ℝ) :
    adMat F U * diagonal (dd F E u) * (cT (sigR (AF F) σ) (adMat F V) * JR (F := F) (AF F) J) =
      adMat F (hd U) * diagonal (fun _ : Fin 1 => d1 F E (u 0)) * (cT (sigR (AF F) σ) (adMat F (hd V)) * JR (F := F) (AF F) J) +
      adMat F (tl U) * diagonal (fun i : Fin r => d1 F E (u i.succ)) * (cT (sigR (AF F) σ) (adMat F (tl V)) * JR (F := F) (AF F) J) := by
  rw [mul_diag_mul, cT_sub_row, cT_sub_row]
  rfl
end GlobalTheory.CompanionTheory.RedCov.Levi
