-- Prove2me | Theorems.hex_07.hex_93.Thm_Formalism_L2_Col_wmp_hStd_osmul_left
-- name    : Formalism.L2.Col.wmp_hStd_osmul_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:30:01.491574+00:00
-- url     : https://prove2.me/theorems/0793f9ba-4592-5fbe-9627-699372bc81e6
-- title:
--   Col: wmp h Std osmul left
-- statement:
--   The Col construction uses the wmp h Std osmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/WmpNatCardQuotEqPowFinrank.lean#L115-L118

import Definitions.hex_39.hex_39.Def_Formalism_LocalToGlobal_Columns_WmLemmas
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_85.hex_2d.Def_Lemmata_GeneralBFactRightMore_Imports
import Definitions.hex_1b.hex_1e.Def_Formalism_LocalToGlobal_Columns_WmpNatCardQuotEqPowFinrank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.wmp_hStd_osmul_left (u z : Sp E n) (s : 𝓞 E) :
    hStd E n (s • u) z = algebraMap (𝓞 E) E (cO E s) * hStd E n u z := by sorry
