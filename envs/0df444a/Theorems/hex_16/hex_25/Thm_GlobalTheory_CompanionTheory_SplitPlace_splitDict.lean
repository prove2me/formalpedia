-- Prove2me | Theorems.hex_16.hex_25.Thm_GlobalTheory_CompanionTheory_SplitPlace_splitDict
-- name    : GlobalTheory.CompanionTheory.SplitPlace.splitDict
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:51:11.089007+00:00
-- url     : https://prove2.me/theorems/16258532-a23b-5f8b-8cfa-ab229fc276c0
-- title:
--   Split Place: split Dict
-- statement:
--   The Split Place construction uses the split Dict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitDictionaryHolds.lean#L103-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitDictionaryHolds.lean#L103-L126

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_1d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitDictionaryHolds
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPlace
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SplitPlace.splitDict : PositivityTheory.Rg.BcB.F.Eig.SplitDict := by sorry
