-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitaryWord.isHecke_lpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:49:49.653947+00:00
-- url     : https://prove2.me/submissions/fcd72ea7-1572-4aec-aeb8-9901aba4b78b

import Mathlib
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_d3.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
import Theorems.hex_96.hex_1f.Thm_GlobalTheory_CompanionTheory_UnitaryWord_isHecke_lone
import Theorems.hex_2a.hex_7c.Thm_GlobalTheory_CompanionTheory_UnitaryWord_isHecke_lconv
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Function
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryWord
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.U
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.UnitaryWord
theorem _root_.solution (hL : LocAlg) {w : Pl E} {K' : Subgroup (UL n w)} (hK : IsLevel (MonoidHom.id _) (KL n w) K')
    {g : UL n w → ℂ} (hg : IsHecke K' g) (k : ℕ) : IsHecke K' (lpow K' g k) := by
  induction k with
  | zero => exact isHecke_lone hL hK
  | succ k ih => exact isHecke_lconv hL hK hg ih
end GlobalTheory.CompanionTheory.UnitaryWord
