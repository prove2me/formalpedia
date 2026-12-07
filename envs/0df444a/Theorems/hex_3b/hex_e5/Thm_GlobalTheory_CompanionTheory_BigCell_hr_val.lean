-- Prove2me | Theorems.hex_3b.hex_e5.Thm_GlobalTheory_CompanionTheory_BigCell_hr_val
-- name    : GlobalTheory.CompanionTheory.BigCell.hr_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:47.836726+00:00
-- url     : https://prove2.me/theorems/3be586e9-fca0-5656-8449-df0c92e648e7
-- title:
--   Big Cell: hr val
-- statement:
--   The Big Cell construction uses the hr val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhdEqPhk.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhdEqPhk.lean#L11-L17

import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BigCell
variable {F : Type} [Field F]
open Classical

theorem GlobalTheory.CompanionTheory.BigCell.hr_val (r : Fin 2 → F) (hv : r 1 ≠ 0) :
    (hr r).val = !![(r 1)⁻¹, 0; r 0, r 1] := by sorry
