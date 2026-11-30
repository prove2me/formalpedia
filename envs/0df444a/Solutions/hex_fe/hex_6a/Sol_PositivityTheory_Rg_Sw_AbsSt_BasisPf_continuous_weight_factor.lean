-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.BasisPf.continuous_weight_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:19:02.131788+00:00
-- url     : https://prove2.me/submissions/8075fe98-9c0d-4fdb-877b-2850ab78a7c7

import Mathlib
import Definitions.hex_21.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FlatEq
import Definitions.hex_16.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisA
import Theorems.hex_f5.hex_4e.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_continuous_mR
import Theorems.hex_2d.hex_d9.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_det_mR_ne
import Theorems.hex_f7.hex_47.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_continuous_first_cayley_block_map
import Theorems.hex_b0.hex_70.Thm_PositivityTheory_Rg_Sw_AbsSt_BasisPf_continuous_second_cayley_block_map
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.BasisPf
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.BasisPf
theorem _root_.solution (hD : CayleyBlocksInvertible) (p q : ℕ) (e : ℤ) : Continuous (F0 (n := n) p q e) := by
  unfold F0 f0
  refine Continuous.mul ((continuous_mR.matrix_det).zpow₀ e fun g => Or.inl (det_mR_ne g)) (Continuous.mul ?_ ?_)
  · exact ((continuous_first_cayley_block_map.comp continuous_mR).matrix_det).zpow₀ _ fun g => Or.inl (hD n g).1
  · exact ((continuous_second_cayley_block_map.comp continuous_mR).matrix_det).zpow₀ _ fun g => Or.inl (hD n g).2
end PositivityTheory.Rg.Sw.AbsSt.BasisPf
