-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppFinTw.split_of_conj_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:16:54.806264+00:00
-- url     : https://prove2.me/submissions/f914a01c-44c5-46a8-9aac-9be8e90feb60

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_67.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKUConjOfComp
import Definitions.hex_31.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocEqOneOfMemGam
import Definitions.hex_3e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfLocalLevelsUnitaryIsOpenIsCompactIsLeve
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppFinTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace GlobalTheory.CompanionTheory.SuppFinTw
theorem _root_.solution {v : Pl E} (h : GlobalTheory.EulerTw.cPl E v ≠ v) : IsSplitAt v := by
  by_contra hv
  exact h (GlobLev.conjSrc_eq_of_not_split hv)
end GlobalTheory.CompanionTheory.SuppFinTw
