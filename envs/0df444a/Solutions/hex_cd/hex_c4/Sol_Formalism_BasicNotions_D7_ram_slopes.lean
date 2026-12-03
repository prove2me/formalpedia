-- Prove2me | solution 1 for Formalism.BasicNotions.D7.ram_slopes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:47.903864+00:00
-- url     : https://prove2.me/submissions/537d9823-2156-4dfa-80ec-adc9de84e0d4

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_ad.hex_93.Thm_Formalism_BasicNotions_HLat_slopes_of_isom
import Theorems.hex_db.hex_50.Thm_Formalism_BasicNotions_D7_MramL_map
import Theorems.hex_93.hex_c1.Thm_Formalism_BasicNotions_D7_MramL_fg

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
open Formalism.BasicNotions.D7
variable (D : D7)
namespace Formalism.BasicNotions.D7
theorem _root_.solution (u : D.what₂.Word) :
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).mu = (D.fm u).ramLat.mu ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).muMax = (D.fm u).ramLat.muMax ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).muMin = (D.fm u).ramLat.muMin ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).lcv = (D.fm u).ramLat.lcv ∧
    ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL).rank = (D.fm u).ramLat.rank :=
  HLat.slopes_of_isom ({ D.div.Nu u with L := DV.MramL D u } : HLat D.what₂.LL) (D.fm u).ramLat (D.nuIn u)
    (D.div_good.2 u) ((D.fm u).lat_good 0).1 (D.nuIn_inj u) (D.nuIn_norm u) (D.MramL_fg u) (D.MramL_map u)
end Formalism.BasicNotions.D7
