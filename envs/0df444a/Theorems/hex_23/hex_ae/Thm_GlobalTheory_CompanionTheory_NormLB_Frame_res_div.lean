-- Prove2me | Theorems.hex_23.hex_ae.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_res_div
-- name    : GlobalTheory.CompanionTheory.NormLB.Frame.res_div
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:58:34.653851+00:00
-- url     : https://prove2.me/theorems/23ae5285-f020-5ebf-8805-a892eac02c40
-- title:
--   Frame: res div
-- statement:
--   The Frame construction uses the res div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L104-L108

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLB
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.LBGerm
variable {X Y : Scheme.{0}} {L : LB X} {W W' : X.Opens}

theorem GlobalTheory.CompanionTheory.NormLB.Frame.res_div (hL : L.IsLB) (e : Frame L W) (e' : Frame L W') {T T' : X.Opens} (hT : T ≤ W) (hT' : T ≤ W')
    (h : T' ≤ T) : Semi.res h (e.div hL e' T hT hT') = e.div hL e' T' (h.trans hT) (h.trans hT') := by sorry
