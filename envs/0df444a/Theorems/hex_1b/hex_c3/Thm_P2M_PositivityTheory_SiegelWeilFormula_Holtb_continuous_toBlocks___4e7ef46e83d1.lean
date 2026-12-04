-- Prove2me | Theorems.hex_1b.hex_c3.Thm_P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___4e7ef46e83d1
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___4e7ef46e83d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:21.196843+00:00
-- url     : https://prove2.me/theorems/1bc3b053-3005-5d80-87b2-8d192eb8132e
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   4e7ef46e83d1: P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   4e7ef46e83d1
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   4e7ef46e83d1 construction uses the P2 M Positivity Theory Siegel Weil Formula Holtb continuous to Blocks   4e7ef46e83d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HolomorphicTheta/ContinuousWeightFactor.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/HolomorphicTheta/ContinuousWeightFactor.lean#L85-L86

import Mathlib
import Definitions.hex_e4.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContinuousQuad
import Definitions.hex_fb.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ZOfSurjBdd
import Definitions.hex_a7.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionUnipotentInvariant
import Definitions.hex_ac.hex_0f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HolomorphicTheta_ContinuousWeightFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Metric Set Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Holtb
open PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.HSt.HolTPf
variable {n : ℕ}

theorem P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___4e7ef46e83d1 : Continuous fun M : M2 n => M.toBlocks₂₂ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Holtb».«continuous_toBlocks₂₂» := P2M_PositivityTheory_SiegelWeilFormula_Holtb_continuous_toBlocks___4e7ef46e83d1
