-- Prove2me | Theorems.hex_2f.hex_3a.Thm_GlobalTheory_CompanionTheory_CellTop_inverse_eq
-- name    : GlobalTheory.CompanionTheory.CellTop.inverse_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:59:56.997146+00:00
-- url     : https://prove2.me/theorems/2f3ae9e8-dfcf-54c0-9867-9da4ed0a234d
-- title:
--   Cell Top: inverse eq
-- statement:
--   The Cell Top construction uses the inverse eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitOfRetract.lean#L32-L33

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix Topology
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.CellTop.inverse_eq {x w : R} (h : IsUnit x) (hw : x * w = 1) : Ring.inverse x = w := by sorry
