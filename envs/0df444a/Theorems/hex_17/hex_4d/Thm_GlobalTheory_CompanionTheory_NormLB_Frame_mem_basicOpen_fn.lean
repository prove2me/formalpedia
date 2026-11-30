-- Prove2me | Theorems.hex_17.hex_4d.Thm_GlobalTheory_CompanionTheory_NormLB_Frame_mem_basicOpen_fn
-- name    : GlobalTheory.CompanionTheory.NormLB.Frame.mem_basicOpen_fn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:58:27.332861+00:00
-- url     : https://prove2.me/theorems/174d489b-b521-5320-ac26-8b6eb90c4850
-- title:
--   Frame: mem basic Open fn
-- statement:
--   The Frame construction uses the mem basic Open fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L180-L185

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

theorem GlobalTheory.CompanionTheory.NormLB.Frame.mem_basicOpen_fn (hL : L.IsLB) (e : Frame L W) {n : ℕ} (s : (lbPow L n).Sec) {x : X} (hx : x ∈ W) :
    x ∈ X.basicOpen (e.fn hL s) ↔ x ∈ nonzeroLocus s := by sorry
