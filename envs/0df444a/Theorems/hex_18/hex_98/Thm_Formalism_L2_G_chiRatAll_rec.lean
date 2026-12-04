-- Prove2me | Theorems.hex_18.hex_98.Thm_Formalism_L2_G_chiRatAll_rec
-- name    : Formalism.L2.G.chiRatAll_rec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T18:10:43.064674+00:00
-- url     : https://prove2.me/theorems/189897c6-a9db-590a-8611-9385330d3396
-- title:
--   G: chi Rat All rec
-- statement:
--   The G construction uses the chi Rat All rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/ChiMemSubfield.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/ChiMemSubfield.lean#L45-L49

import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.G.chiRatAll_rec (T : ∀ u : D.what₂.Word, Forms0 D u) (u : D.what₂.Word) (h : LevelZeroCharacterRational T u) :
    ChiRatAll ((T u).cls0).lev D.what₂.embLL := by sorry
