-- Prove2me | Theorems.hex_39.hex_8e.Thm_Formalism_L2_Col_Fields_absNorm_conjO
-- name    : Formalism.L2.Col.Fields.absNorm_conjO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T05:31:05.532272+00:00
-- url     : https://prove2.me/theorems/398ec699-67aa-5fa6-9137-6fd9a983b086
-- title:
--   Fields: abs Norm conj O
-- statement:
--   The Fields construction uses the abs Norm conj O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L613-L619
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BaseLemmas.lean#L613-L619

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.Fields
variable (X : Fields)

theorem Formalism.L2.Col.Fields.absNorm_conjO (a : 𝓞 X.E) :
    Ideal.absNorm (Ideal.span {X.conjO a}) = Ideal.absNorm (Ideal.span {a}) := by sorry
