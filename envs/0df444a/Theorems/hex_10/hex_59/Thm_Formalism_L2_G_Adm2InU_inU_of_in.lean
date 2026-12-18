-- Prove2me | Theorems.hex_10.hex_59.Thm_Formalism_L2_G_Adm2InU_inU_of_in
-- name    : Formalism.L2.G.Adm2InU.inU_of_in
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:37:13.878571+00:00
-- url     : https://prove2.me/theorems/1059e599-90ef-544a-bd4c-1cf9883275a4
-- title:
--   Adm2 In U: in U of in
-- statement:
--   The Adm2 In U construction uses the in U of in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean#L340-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/AdmissibleAtGeneratorPlaces.lean#L340-L348

import Definitions.hex_cb.hex_8d.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleOfInclusion
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Adm2InU
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.L2.G.Adm2InU.inU_of_in {𝒞 : FamClass} (h : Formalism.L2.G.Adm2In.Adm2In 𝒞) : Adm2InU 𝒞 := by sorry
