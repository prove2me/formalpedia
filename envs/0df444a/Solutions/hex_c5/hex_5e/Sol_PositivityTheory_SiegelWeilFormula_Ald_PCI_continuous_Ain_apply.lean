-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ald.PCI.continuous_Ain_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:47:16.115006+00:00
-- url     : https://prove2.me/submissions/7974f781-060d-4e1a-acd1-44c419b924ef

import Definitions.hex_16.hex_8b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_NormIteratedFDerivBLe
import Definitions.hex_d6.hex_4a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ContinuousAinApply
import Theorems.hex_7b.hex_11.Thm_PositivityTheory_SiegelWeilFormula_Ald_PCI_Ain_eq
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff LineDeriv
open MeasureTheory Set Filter Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.PCI
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {κ' κ'' : Type} [Fintype κ']
  [Fintype κ'']
namespace PositivityTheory.SiegelWeilFormula.Ald.PCI
theorem _root_.solution (x : κ' ⊕ κ'' → W) : Continuous fun s : ℝ => Ain s x := by
  rw [show (fun s : ℝ => Ain s x) = fun s : ℝ => Ain 0 x + s • inr2 (x ∘ Sum.inr) from funext fun s => Ain_eq s x]
  exact continuous_const.add (continuous_id.smul continuous_const)
end PositivityTheory.SiegelWeilFormula.Ald.PCI
