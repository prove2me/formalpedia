-- Prove2me | Theorems.hex_43.hex_4a.Thm_Formalism_BasicNotions_gat_ellWt_le
-- name    : Formalism.BasicNotions.gat_ellWt_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:05:22.403566+00:00
-- url     : https://prove2.me/theorems/434a1076-3c03-473f-8556-ef9c17f6dbc6
-- title:
--   Basic Notions: gat ell Wt le
-- statement:
--   The Basic Notions construction uses the gat ell Wt le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L212-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/ColumnWeightSpreadOffTop.lean#L212-L228

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.FrobeniusOrbits
noncomputable section
open Formalism Formalism.BasicNotions
variable {D : D7}
variable {L : SizeData₂ D}

theorem Formalism.BasicNotions.gat_ellWt_le (P : ParameterChoice' D L) (T : GatTies D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) (v : Fin (D.gat u w h).P.nV)
    (s : Fin ((D.gat u w h).P.n' v)) :
    (ellWt ((D.gat u w h).P.lam0 v s) : ℝ) ≤ 3 * L.sc.a := by sorry
