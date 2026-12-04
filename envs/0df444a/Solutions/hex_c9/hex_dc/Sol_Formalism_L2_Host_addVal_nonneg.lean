-- Prove2me | solution 1 for Formalism.L2.Host.addVal_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:29.130329+00:00
-- url     : https://prove2.me/submissions/4156d1ad-e5fc-4102-ab0b-b9a87626969a

import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.L2.Forms
variable {E : Type*} [Field E] [NumberField E]
namespace Formalism.L2.Host
theorem _root_.solution (ν : AddValuation E (WithTop ℤ)) (x : 𝓞 E) : 0 ≤ ν (x : E) := by
  let v := AddValuation.toValuation ν
  have h1 : IsIntegral v.integer (x : E) := (RingOfIntegers.isIntegral_coe x).tower_top
  have h2 := (Valuation.integer.integers v).mem_of_integral h1
  rw [Valuation.mem_integer_iff] at h2
  have h3 : Multiplicative.ofAdd (OrderDual.toDual (ν (x : E))) ≤
      Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) := h2
  exact OrderDual.toDual_le_toDual.mp (Multiplicative.ofAdd_le.mp h3)
end Formalism.L2.Host
