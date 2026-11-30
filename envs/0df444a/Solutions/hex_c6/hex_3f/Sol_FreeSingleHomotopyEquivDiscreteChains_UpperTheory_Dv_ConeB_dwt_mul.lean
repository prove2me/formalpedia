-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.dwt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:14:15.847121+00:00
-- url     : https://prove2.me/submissions/63e5c96a-b400-48ac-90ef-fb797e42d131

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Theorems.hex_c4.hex_38.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_wt_mul
import Theorems.hex_68.hex_37.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_nm_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FreeSingleHomotopyEquivDiscreteChains FreeSingleHomotopyEquivDiscreteChains.UpperTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
open MeasureTheory
variable {ι : Type} [Fintype ι]
namespace FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
theorem _root_.solution (κ : ι → ℤ) (e : ℕ) (s t : ι → ℂ) : dwt κ e (s * t) = dwt κ e s * dwt κ e t := by
  simp only [dwt, wt_mul, nm_mul, Complex.ofReal_mul, mul_inv]
  ring
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
