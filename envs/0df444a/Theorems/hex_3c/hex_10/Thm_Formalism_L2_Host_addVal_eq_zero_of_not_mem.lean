-- Prove2me | Theorems.hex_3c.hex_10.Thm_Formalism_L2_Host_addVal_eq_zero_of_not_mem
-- name    : Formalism.L2.Host.addVal_eq_zero_of_not_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:33:08.39976+00:00
-- url     : https://prove2.me/theorems/3c1076a5-a451-5ec0-8e6a-ab89eccff718
-- title:
--   Host: add Val eq zero of not mem
-- statement:
--   The Host construction uses the add Val eq zero of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/UnramT.lean#L26-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/UnramT.lean#L26-L38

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

theorem Formalism.L2.Host.addVal_eq_zero_of_not_mem (ν : AddValuation E (WithTop ℤ)) (P : Ideal (𝓞 E)) (hP : P.IsMaximal)
    (hPν : ∀ y ∈ P, 0 < ν (y : E)) (s : 𝓞 E) (hs : s ∉ P) : ν (s : E) = 0 := by sorry
