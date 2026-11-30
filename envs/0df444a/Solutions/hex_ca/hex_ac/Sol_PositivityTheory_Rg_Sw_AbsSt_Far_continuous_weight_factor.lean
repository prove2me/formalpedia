-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Far.continuous_weight_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:55:29.156127+00:00
-- url     : https://prove2.me/submissions/8b0b54b9-c8d5-4e34-a484-6fdc8c485658

import Mathlib
import Definitions.hex_36.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightAlt
import Definitions.hex_ee.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMap
import Theorems.hex_64.hex_52.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_continuous_mR
import Theorems.hex_29.hex_65.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_continuous_first_cayley_block_map
import Theorems.hex_36.hex_1b.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_continuous_second_cayley_block_map
import Theorems.hex_12.hex_ee.Thm_PositivityTheory_Rg_Sw_AbsSt_Far_det_mR_ne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Far
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.Far
theorem _root_.solution (hD : CayleyBlocksInvertible) (p q : ℕ) (e : ℤ) : Continuous (F0 (n := n) p q e) := by
  have hm : Continuous (mR : GR n → M2 n) := continuous_mR
  have hd : Continuous fun g : GR n => (mR g).det := hm.matrix_det
  have h1 : Continuous fun g : GR n => (u1 (mR g)).det := (continuous_first_cayley_block_map.comp hm).matrix_det
  have h2 : Continuous fun g : GR n => (u2 (mR g)).det := (continuous_second_cayley_block_map.comp hm).matrix_det
  unfold F0 f0
  exact (hd.zpow₀ e fun g => Or.inl (det_mR_ne g)).mul
    ((h1.zpow₀ _ fun g => Or.inl (hD n g).1).mul (h2.zpow₀ _ fun g => Or.inl (hD n g).2))
end PositivityTheory.Rg.Sw.AbsSt.Far
