-- Prove2me | Theorems.hex_0b.hex_d5.Thm_Formalism_L2_Fam_NPC_BaseC_oc_adic
-- name    : Formalism.L2.Fam.NPC.BaseC.oc_adic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:47:37.718789+00:00
-- url     : https://prove2.me/theorems/0bd581a3-9bba-56b0-875f-aabda38b8007
-- title:
--   Base C: oc adic
-- statement:
--   The Base C construction uses the oc adic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCBase.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCBase.lean#L38-L38

import Definitions.hex_ea.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Formalism.BasicNotions.Loc TensorProduct
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
variable {what₂} (X : CoefIn what₂)

theorem Formalism.L2.Fam.NPC.BaseC.oc_adic (j w) : IsAdic (IsLocalRing.maximalIdeal (OcC X j w)) := by sorry
