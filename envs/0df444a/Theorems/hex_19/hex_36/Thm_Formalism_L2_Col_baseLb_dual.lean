-- Prove2me | Theorems.hex_19.hex_36.Thm_Formalism_L2_Col_baseLb_dual
-- name    : Formalism.L2.Col.baseLb_dual
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:16.69715+00:00
-- url     : https://prove2.me/theorems/1936bb43-f6e3-597f-a4f6-70f1e1fc5a12
-- title:
--   Col: base Lb dual
-- statement:
--   The Col construction uses the base Lb dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L256-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelCls.lean#L256-L266

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.baseLb_dual {T : ℕ} {pi : 𝓞 E} (hpi : ∀ P ∈ ST, pi ∈ P.asIdeal) (hT : pi * cO E pi = (T : 𝓞 E)) :
    ∀ y ∈ Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST),
      (T : E) • y ∈ baseLb E n ST := by sorry
