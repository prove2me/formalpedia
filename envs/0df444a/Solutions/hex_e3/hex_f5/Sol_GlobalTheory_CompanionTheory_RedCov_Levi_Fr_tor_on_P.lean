-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.Fr.tor_on_P
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:42:42.272478+00:00
-- url     : https://prove2.me/submissions/a3b0c8a9-00d8-4f2f-96ec-4085511cbd4c

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_c4.hex_75.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_tor_P
import Theorems.hex_4e.hex_43.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_tor_eq
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_tM_cons_right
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
variable (h : Fr (sigR (AF F) σ) (JR (AF F) J) (JR (AF F) J') (adMat F P) (adMat F Q) (adMat F (hd X)) (adMat F (hd Y)))
include h
namespace GlobalTheory.CompanionTheory.RedCov.Levi
namespace Fr
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {a : (Fin (r + 1) → ℝ) → GAd σ J}
    (ha : IsTorus σ J X Y a) (c : ℝ) : (matHom _ σ J (a (Fin.cons c 0))).1 * adMat F P = adMat F P := by
  rw [tor_eq hσ hJ hW ha, tM_cons_right]
  exact h.tor_P _ _
end Fr
end GlobalTheory.CompanionTheory.RedCov.Levi
