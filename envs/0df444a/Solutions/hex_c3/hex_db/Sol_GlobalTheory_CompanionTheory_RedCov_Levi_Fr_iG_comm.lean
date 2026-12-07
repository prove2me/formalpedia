-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.Fr.iG_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:42:40.185957+00:00
-- url     : https://prove2.me/submissions/873e3241-cdca-4d47-b764-6dcb8c163390

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_4d.hex_d8.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_tor_comm
import Theorems.hex_02.hex_27.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_val
import Theorems.hex_4e.hex_43.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_tor_eq
import Theorems.hex_22.hex_1f.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_tM_cons_right
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_27.hex_b7.Thm_P2M_PositivityTheory_ThKEst_Sieg_rId_zero__7cc54c556a5a
import Theorems.hex_e8.hex_be.Thm_PositivityTheory_ThKEst_Sieg_rId_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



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
namespace GlobalTheory.CompanionTheory.RedCov.Levi
namespace Fr
theorem _root_.solution (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {a : (Fin (r + 1) → ℝ) → GAd σ J}
    (ha : IsTorus σ J X Y a) (c : ℝ) (g : GAd σ J') : Commute (a (Fin.cons c 0)) (h.iG g) := by
  refine matHom_injective _ σ J (Units.ext ?_)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, Fr.iG_val, tor_eq hσ hJ hW ha, tM_cons_right]
  exact h.tor_comm _ _ _
end Fr
end GlobalTheory.CompanionTheory.RedCov.Levi
