-- Prove2me | Theorems.hex_29.hex_53.Thm_GlobalTheory_CompanionTheory_UnitCell_unitCrit
-- name    : GlobalTheory.CompanionTheory.UnitCell.unitCrit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:03:00.417761+00:00
-- url     : https://prove2.me/theorems/29539550-339b-5235-ba11-f1491b841a1c
-- title:
--   Unit Cell: unit Crit
-- statement:
--   The Unit Cell construction uses the unit Crit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinianFields.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArtinianFields.lean#L105-L106

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_90.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianFields
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta GlobalTheory.AdelicU PositivityTheory.Rg.Rsw.L
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitCell

theorem GlobalTheory.CompanionTheory.UnitCell.unitCrit : PositivityTheory.Rg.Rsw.L.IdemEx → PositivityTheory.Rg.Rsw.Cell.UnitCrit := by sorry
