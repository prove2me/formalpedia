-- Prove2me | Theorems.hex_2b.hex_d5.Thm_Formalism_L2_Col_reduction_div_of_sub_one_mem
-- name    : Formalism.L2.Col.reduction_div_of_sub_one_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:16:37.553584+00:00
-- url     : https://prove2.me/theorems/2bd5aa01-2d5d-5eac-b1ec-1451943cf111
-- title:
--   Col: reduction div of sub one mem
-- statement:
--   The Col construction uses the reduction div of sub one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L285-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedTilA.lean#L285-L310

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.Col.reduction_div_of_sub_one_mem (w : Pl E) {pi : 𝓞 E} (hpi : pi - 1 ∈ w.asIdeal) {a : E} (h : IntAt w a) :
    redP w (a / algebraMap (𝓞 E) E pi) = redP w a := by sorry
