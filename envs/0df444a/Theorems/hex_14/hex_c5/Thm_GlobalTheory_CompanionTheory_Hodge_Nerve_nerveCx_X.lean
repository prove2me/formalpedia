-- Prove2me | Theorems.hex_14.hex_c5.Thm_GlobalTheory_CompanionTheory_Hodge_Nerve_nerveCx_X
-- name    : GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:43:10.159709+00:00
-- url     : https://prove2.me/theorems/14c51190-3c2d-5f51-9260-d9150e6db2dd
-- title:
--   Nerve: nerve Cx X
-- statement:
--   The Nerve construction uses the nerve Cx X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean#L81-L81

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
variable {C : Type} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.Hodge.Nerve.nerveCx_X (G : C ⥤ ModuleCat.{0} R) (n : ℕ) : (nerveCx.obj G).X n = ModuleCat.of R (NC G n) := by sorry
