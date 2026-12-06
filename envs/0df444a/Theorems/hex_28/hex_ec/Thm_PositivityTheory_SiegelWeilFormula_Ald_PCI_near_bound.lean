-- Prove2me | Theorems.hex_28.hex_ec.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_near_bound
-- name    : PositivityTheory.SiegelWeilFormula.Ald.PCI.near_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:23.844717+00:00
-- url     : https://prove2.me/theorems/28ec6a1d-d8e0-59ec-aa82-2673bbbacfe2
-- title:
--   PCI: near bound
-- statement:
--   The PCI construction uses the near bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormIteratedFDerivBLe.lean#L28-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/NormIteratedFDerivBLe.lean#L28-L64

import Definitions.hex_4e.hex_e4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormAinApplyLe
import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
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
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']

theorem PositivityTheory.SiegelWeilFormula.Ald.PCI.near_bound (h : SchwartzMap (κ' ⊕ κ'' → W) ℂ) {R : ℝ} (hR : 0 ≤ R) (k m : ℕ) (x : κ' ⊕ κ'' → W)
    (hx : ‖x ∘ Sum.inr‖ ≤ R) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y => ∫ s in Ioc (0 : ℝ) 1, h (Ain s y)) x‖ ≤
      SchwartzMap.seminorm ℝ k m h + R ^ k * SchwartzMap.seminorm ℝ 0 m h := by sorry
