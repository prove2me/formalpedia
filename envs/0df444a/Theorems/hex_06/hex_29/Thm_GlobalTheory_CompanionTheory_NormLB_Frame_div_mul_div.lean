-- Prove2me | Theorems.hex_06.hex_29.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_div_mul_div
-- name    : GlobalTheory.CompanionTheory.NormLB.Frame.div_mul_div
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:19:55.809272+00:00
-- url     : https://prove2.me/theorems/0629fedc-8246-4433-a484-b33e98201ef1
-- title:
--   Frame: div mul div
-- statement:
--   The Frame construction uses the div mul div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L116-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L116-L124

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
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

theorem GlobalTheory.CompanionTheory.NormLB.Frame.div_mul_div (hL : L.IsLB) {W'' : X.Opens} (e : Frame L W) (e' : Frame L W') (e'' : Frame L W'')
    {T : X.Opens} (h : T ≤ W) (h' : T ≤ W') (h'' : T ≤ W'') :
    e.div hL e' T h h' * e'.div hL e'' T h' h'' = e.div hL e'' T h h'' := by sorry
