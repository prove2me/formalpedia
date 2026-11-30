-- Prove2me | Theorems.hex_15.hex_dd.Thm_Formalism_BasicNotions_LatCmp_lenMN_unserved
-- name    : Formalism.BasicNotions.LatCmp.lenMN_unserved
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:34:51.921762+00:00
-- url     : https://prove2.me/theorems/15dd8c43-78f5-4118-9e85-09354b4315dd
-- title:
--   Lat Cmp: len MN unserved
-- statement:
--   The Lat Cmp construction uses the len MN unserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1152-L1156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L1152-L1156

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.LatCmp
open Formalism.MainNotions.G IsDedekindDomain IsDiscreteValuationRing
variable {D : D7}

theorem Formalism.BasicNotions.LatCmp.lenMN_unserved {L : SizeData₂ D} (hNu : DV.NuDef D L) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : DV.LocEq (D.plEq w) (L.NuLat u) (DV.MramL D u)) : L.lenMN u w = 0 := by sorry
