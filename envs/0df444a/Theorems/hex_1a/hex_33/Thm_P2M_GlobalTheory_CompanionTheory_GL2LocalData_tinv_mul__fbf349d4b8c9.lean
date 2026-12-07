-- Prove2me | Theorems.hex_1a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_GL2LocalData_tinv_mul__fbf349d4b8c9
-- name    : P2M_GlobalTheory_CompanionTheory_GL2LocalData_tinv_mul__fbf349d4b8c9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:32:41.810463+00:00
-- url     : https://prove2.me/theorems/1a33fba4-398c-5bdb-9e97-41c690c5dfd4
-- title:
--   P2 M Global Theory Companion Theory GL2 Local Data tinv mul  fbf349d4b8c9: P2 M Global Theory Companion Theory GL2 Local Data tinv mul  fbf349d4b8c9
-- statement:
--   The P2 M Global Theory Companion Theory GL2 Local Data tinv mul  fbf349d4b8c9 construction uses the P2 M Global Theory Companion Theory GL2 Local Data tinv mul  fbf349d4b8c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationFourthHypothesis.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalFunctionalEquationFourthHypothesis.lean#L7-L11

import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData

theorem P2M_GlobalTheory_CompanionTheory_GL2LocalData_tinv_mul__fbf349d4b8c9 {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n] (h g : GL n F) :
    tinv (h * g) = tinv h * tinv g := by sorry

alias «GlobalTheory».«CompanionTheory».«GL2LocalData».«tinv_mul'» := P2M_GlobalTheory_CompanionTheory_GL2LocalData_tinv_mul__fbf349d4b8c9
