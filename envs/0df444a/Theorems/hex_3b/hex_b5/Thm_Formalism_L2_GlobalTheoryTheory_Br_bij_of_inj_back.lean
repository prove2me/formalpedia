-- Prove2me | Theorems.hex_3b.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_Br_bij_of_inj_back
-- name    : Formalism.L2.GlobalTheoryTheory.Br.bij_of_inj_back
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:32:35.247484+00:00
-- url     : https://prove2.me/theorems/3bb53812-ef5e-58f7-aafd-cb5d59b43446
-- title:
--   Br: bij of inj back
-- statement:
--   The Br construction uses the bij of inj back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/StabiliserBijectiveOfInjection.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/StabiliserBijectiveOfInjection.lean#L9-L12

import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_d0.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfInjection
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.Br.bij_of_inj_back {A B : Type} [Finite A] (f : A → B) (hf : Function.Injective f) (g : B → A) (hg : Function.Injective g) :
    Function.Bijective f := by sorry
