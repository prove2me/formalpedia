-- Prove2me | Theorems.hex_2d.hex_16.Thm_P2M_GlobalTheory_CompanionTheory_LocVan_Frame_perp_perp__7eba28cc9e10
-- name    : P2M_GlobalTheory_CompanionTheory_LocVan_Frame_perp_perp__7eba28cc9e10
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:09:43.908826+00:00
-- url     : https://prove2.me/theorems/2d160dca-e89e-5af0-824e-1fd1a04fdcf7
-- title:
--   P2 M Global Theory Companion Theory Loc Van Frame perp perp  7eba28cc9e10: P2 M Global Theory Companion Theory Loc Van Frame perp perp  7eba28cc9e10
-- statement:
--   The P2 M Global Theory Companion Theory Loc Van Frame perp perp  7eba28cc9e10 construction uses the P2 M Global Theory Companion Theory Loc Van Frame perp perp  7eba28cc9e10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBasisDiagonalTwistedCentralizer.lean#L50-L69

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
import Definitions.hex_64.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBasisDiagonalTwistedCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc GlobalTheory.CompanionTheory.LocVan
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan GlobalTheory.CompanionTheory.LocVan.Frame
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_LocVan_Frame_perp_perp__7eba28cc9e10 (W : Submodule ℂ (Fin n → ℂ)) :
    perp (starRingEnd ℂ) (perp (starRingEnd ℂ) W) = W := by sorry

alias «GlobalTheory».«CompanionTheory».«LocVan».«Frame».«perp_perp'» := P2M_GlobalTheory_CompanionTheory_LocVan_Frame_perp_perp__7eba28cc9e10
