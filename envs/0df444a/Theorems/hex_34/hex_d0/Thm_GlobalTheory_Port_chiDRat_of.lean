-- Prove2me | Theorems.hex_34.hex_d0.Thm_GlobalTheory_Port_chiDRat_of
-- name    : GlobalTheory.Port.chiDRat_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T22:48:08.386747+00:00
-- url     : https://prove2.me/theorems/34d0a9a0-55a8-5d01-bf53-eea1e8cb7848
-- title:
--   Port: chi DRat of
-- statement:
--   The Port construction uses the chi DRat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnifPow.lean#L161-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ExistsUnifPow.lean#L161-L172

import Mathlib
import Definitions.hex_c3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MemberChainFormsLevelPrimeEqMember
import Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
import Definitions.hex_c0.hex_16.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypChi
import Definitions.hex_03.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnifPow
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Port
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChartsLv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
variable {D : D7}

theorem GlobalTheory.Port.chiDRat_of {C : CharFrame D} (T : DtTied D C) (hV : C.chiPsi.ValuesIn 0 D.what₂.embLL) : ChiDRat D := by sorry
