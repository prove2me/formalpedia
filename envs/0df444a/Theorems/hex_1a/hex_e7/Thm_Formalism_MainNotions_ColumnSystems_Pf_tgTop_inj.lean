-- Prove2me | Theorems.hex_1a.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_tgTop_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.tgTop_inj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:13:51.494878+00:00
-- url     : https://prove2.me/theorems/1ae7d96a-0816-5dcf-95cd-500da5ef0399
-- title:
--   Pf: tg Top inj
-- statement:
--   The Pf construction uses the tg Top inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TgProdPlaces.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/TgProdPlaces.lean#L27-L44

import Definitions.hex_dc.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RestSegCore
import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.tgTop_inj (X : Loc) : Function.Injective (tgTop X) := by sorry
