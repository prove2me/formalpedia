-- Prove2me | Theorems.hex_25.hex_94.Thm_Formalism_MainNotions_G_CmpJ_chainMu_Kz
-- name    : Formalism.MainNotions.G.CmpJ.chainMu_Kz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:16:06.645976+00:00
-- url     : https://prove2.me/theorems/25943bcd-30a7-5e39-a027-e3a124c73e48
-- title:
--   Cmp J: chain Mu Kz
-- statement:
--   The Cmp J construction uses the chain Mu Kz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L107-L109

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u μ w h Lv}

theorem Formalism.MainNotions.G.CmpJ.chainMu_Kz (S : CmpUpMu c Tw u μ w h Lv) (j : ℕ) (hj : j < D.R.m) :
    (chainMu S).Kz j = extK (S.cmp j) (S.cmp (j + 1)) ((Tw.fm u μ).lat j).b (S.li j hj.le) (KLxMu Tw u μ j) := by sorry
