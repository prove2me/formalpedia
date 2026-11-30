-- Prove2me | Theorems.hex_2b.hex_b6.Thm_GlobalTheory_CompanionTheory_NormLB_isLB_normLB
-- name    : GlobalTheory.CompanionTheory.NormLB.isLB_normLB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:42:35.408219+00:00
-- url     : https://prove2.me/theorems/2bb66382-91a7-524b-9a14-022fd5d4fc1a
-- title:
--   Norm LB: is LB norm LB
-- statement:
--   The Norm LB construction uses the is LB norm LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L209-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescent.lean#L209-L215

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
variable (q : X ⟶ Y) (N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V))
variable {q N}

theorem GlobalTheory.CompanionTheory.NormLB.isLB_normLB (hN : NormRes q N) (hL : L.IsLB) (hc : ∀ y : Y, ∃ c : (normLB q N hL).ι, y ∈ c.1) :
    (normLB q N hL).IsLB := by sorry
