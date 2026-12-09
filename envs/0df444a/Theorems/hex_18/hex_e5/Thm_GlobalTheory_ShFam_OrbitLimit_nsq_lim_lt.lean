-- Prove2me | Theorems.hex_18.hex_e5.Thm_GlobalTheory_ShFam_OrbitLimit_nsq_lim_lt
-- name    : GlobalTheory.ShFam.OrbitLimit.nsq_lim_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T17:39:41.074036+00:00
-- url     : https://prove2.me/theorems/18e58ac1-3f1a-5f5e-8bac-c327693f8b09
-- title:
--   Orbit Limit: nsq lim lt
-- statement:
--   The Orbit Limit construction uses the nsq lim lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L72-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TrivialMonodromyOrbitConvergesSymmetricDomain.lean#L72-L90

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_86.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfB
import Definitions.hex_96.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_DetSubUpper
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrivialMonodromyOrbitConvergesSymmetricDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.BdArc Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.OrbitLimit

theorem GlobalTheory.ShFam.OrbitLimit.nsq_lim_lt {n : ℕ} {T h c : ℝ} (hh : 0 < h) {u : ℂ → Fin n → ℂ}
    (hd : ∀ a, DifferentiableOn ℂ (fun w => u w a) {w | T < w.im})
    (hp : ∀ w : ℂ, T < w.im → u (w + h) = u w) (hb : ∀ w : ℂ, T < w.im → nsq (u w) < c) {L : Fin n → ℂ}
    (hL : ∀ a, Tendsto (fun w => u w a) imTop (𝓝 (L a))) : nsq L < c := by sorry
