-- Prove2me | Theorems.hex_10.hex_d8.Thm_GlobalTheory_CompanionTheory_GE_uniformGen_of_gradedNoeth
-- name    : GlobalTheory.CompanionTheory.GE.uniformGen_of_gradedNoeth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:16:51.639499+00:00
-- url     : https://prove2.me/theorems/10d8b6c6-2102-5470-b18b-70b056934789
-- title:
--   GE: uniform Gen of graded Noeth
-- statement:
--   The GE construction uses the uniform Gen of graded Noeth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformGenerationOfVanishing.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformGenerationOfVanishing.lean#L17-L31

import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_62.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpiStatement
import Definitions.hex_1e.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelSequenceCoherentStatement
import Definitions.hex_f1.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelOperatorsSpanEventuallyStatement
import Definitions.hex_03.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformSpanEventuallyStatement
import Definitions.hex_23.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedVanishingSectionsSpanStatement
import Definitions.hex_23.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformGenerationOfVanishing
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.uniformGen_of_gradedNoeth : GradedNoeth → UniformVanishing → UniformGen := by sorry
