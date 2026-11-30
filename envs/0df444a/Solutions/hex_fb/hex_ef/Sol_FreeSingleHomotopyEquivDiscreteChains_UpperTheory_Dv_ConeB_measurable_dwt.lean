-- Prove2me | solution 1 for FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB.measurable_dwt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:17:26.609601+00:00
-- url     : https://prove2.me/submissions/a17e5095-d17a-40da-9910-71cdab8c2e5a

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Theorems.hex_b1.hex_c7.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_measurable_wt
import Theorems.hex_65.hex_da.Thm_FreeSingleHomotopyEquivDiscreteChains_UpperTheory_Dv_ConeB_continuous_nm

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
theorem _root_.solution (κ : ι → ℤ) (e : ℕ) : Measurable (dwt κ e) :=
  ((measurable_wt κ e).mul (Complex.measurable_ofReal.comp continuous_nm.measurable)).inv
end FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB
