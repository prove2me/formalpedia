-- Prove2me | solution 1 for Formalism.L2.Col.hi_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:43:14.135155+00:00
-- url     : https://prove2.me/submissions/4b6b9b0b-71e7-4d36-9b96-eca5b2a8a1e5

import Definitions.hex_7a.hex_64.Def_Formalism_LocalToGlobal_Columns_HeckeInertLemmas
import Definitions.hex_70.hex_19.Def_Formalism_LocalToGlobal_Columns_MemOfSmulMemOfAddEqOne
import Definitions.hex_63.hex_18.Def_Formalism_LocalToGlobal_Columns_HeckeInertSq
import Theorems.hex_ba.hex_e2.Thm_Formalism_L2_Col_hi_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module Pointwise
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {α β : 𝓞 E} (hab : α + β = 1) {X X₁ N M : Submodule (𝓞 E) (Sp E n)}
    (hXN : HiRel α X N) (hXM : HiRel β X M) (h1N : HiRel α X₁ N) (h1M : HiRel β X₁ M) : X = X₁ := le_antisymm (hi_le hab hXN hXM h1N h1M) (hi_le hab h1N h1M hXN hXM)
end Formalism.L2.Col
