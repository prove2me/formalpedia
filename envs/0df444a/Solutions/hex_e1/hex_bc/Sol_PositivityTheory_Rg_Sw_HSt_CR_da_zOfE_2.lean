-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.HSt.CR.da_zOfE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:22.995317+00:00
-- url     : https://prove2.me/submissions/e945cbe1-64aa-463a-b628-f7a2c0bc8147

import Definitions.hex_b7.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolomorphicScalarSection
import Definitions.hex_fd.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DifferentiableAtFirstCayleyBlock
import Theorems.hex_69.hex_2a.Thm_PositivityTheory_Rg_Sw_HSt_CR_zOfE_eq
import Theorems.hex_1e.hex_04.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_mul
import Theorems.hex_54.hex_44.Thm_PositivityTheory_Rg_Sw_HSt_CR_differentiableAt_first_cayley_block
import Theorems.hex_ff.hex_64.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_Nm
import Theorems.hex_44.hex_95.Thm_PositivityTheory_Rg_Sw_HSt_CR_da_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CR
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.Sw.HSt.CR
theorem _root_.solution (x : M2 n) (h : (u1 x).det ≠ 0) : DifferentiableAt ℂ zOfE x := by
  have e : zOfE = fun y : M2 n => Nm y * (u1 y)⁻¹ := funext zOfE_eq
  rw [e]
  exact da_mul (da_Nm x) (da_inv (differentiableAt_first_cayley_block x) h)
end PositivityTheory.Rg.Sw.HSt.CR
