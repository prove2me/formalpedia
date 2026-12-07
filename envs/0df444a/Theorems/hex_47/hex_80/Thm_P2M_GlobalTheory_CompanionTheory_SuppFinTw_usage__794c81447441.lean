-- Prove2me | Theorems.hex_47.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_SuppFinTw_usage__794c81447441
-- name    : P2M_GlobalTheory_CompanionTheory_SuppFinTw_usage__794c81447441
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:16:19.187172+00:00
-- url     : https://prove2.me/theorems/47805a0b-a1ff-54cc-9e98-fd10dbda9dcb
-- title:
--   P2 M Global Theory Companion Theory Supp Fin Tw usage  794c81447441: P2 M Global Theory Companion Theory Supp Fin Tw usage  794c81447441
-- statement:
--   The P2 M Global Theory Companion Theory Supp Fin Tw usage  794c81447441 construction uses the P2 M Global Theory Companion Theory Supp Fin Tw usage  794c81447441 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfTwistConjugatePlace.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralOfTwistConjugatePlace.lean#L114-L116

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

theorem P2M_GlobalTheory_CompanionTheory_SuppFinTw_usage__794c81447441 {w : Pl E} (hw : ¬ IsSplitAt w) (g : Gf E a b) :
    atH a b w (thP E a b g) = thW a b w (atH a b w g) := by sorry

alias «GlobalTheory».«CompanionTheory».«SuppFinTw».«usage₇» := P2M_GlobalTheory_CompanionTheory_SuppFinTw_usage__794c81447441
