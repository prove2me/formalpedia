-- Prove2me | Theorems.hex_3c.hex_c2.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_Ain_apply
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.Ain_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:40.739251+00:00
-- url     : https://prove2.me/theorems/3cc29553-9c24-5c23-9a56-ee4605ec18d2
-- title:
--   PCI: Ain apply
-- statement:
--   The PCI construction uses the Ain apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormAinApplyLe.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormAinApplyLe.lean#L18-L18

import Definitions.hex_a5.hex_1e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_IteratedFDerivIntegral
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {κ' κ'' : Type} [Fintype κ'] [Fintype κ'']

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.Ain_apply (s : ℝ) (x : κ' ⊕ κ'' → W) (j : κ' ⊕ κ'') : Ain s x j = sc s j • x j := by sorry
