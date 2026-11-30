-- Prove2me | Theorems.hex_36.hex_83.Thm_LateralTheory_EWeil_Gys_LV_GluePf_glue_of
-- name    : LateralTheory.EWeil.Gys.LV.GluePf.glue_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:38:03.698697+00:00
-- url     : https://prove2.me/theorems/36837a99-51fd-5368-a839-e81b8e96c043
-- title:
--   Glue Pf: glue of
-- statement:
--   The Glue Pf construction uses the glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/GluePf.lean#L18-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/WeilConjectures/GluePf.lean#L18-L48

import Definitions.hex_b5.hex_44.Def_Development_EtaleCohomology_WeilConjectures_LocalVanCut
import Definitions.hex_67.hex_56.Def_Development_EtaleCohomology_WeilConjectures_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.LV LateralTheory.EWeil.Gys.LV.GluePf
open LateralTheory.EWeil LateralTheory.EWeil.Gys LateralTheory.EWeil.Gys.LV

theorem LateralTheory.EWeil.Gys.LV.GluePf.glue_of (hS : Sig) (hF : ShvSigma) : Glue := by sorry
