-- Prove2me | Theorems.hex_1e.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_pair
-- name    : GlobalTheory.CompanionTheory.Ar.LineGen.pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:14.225803+00:00
-- url     : https://prove2.me/theorems/1ea5cb5b-136c-4eb6-91f2-950cbd8b65e5
-- title:
--   Line Gen: pair
-- statement:
--   The Line Gen construction uses the pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGlobalGenerators.lean#L150-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGlobalGenerators.lean#L150-L216

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_36.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineBundleGlobalGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LineGen
open GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.LineGen.pair {κ : Type} {x : κ → Ω} {Λ : Lat ξ Ω} (hT : CoordTie ℤ ξ x) {c c' : κ} (hc : x c ≠ 0)
    (hc' : x c' ≠ 0) {g g' b b' : Ω} {e : ℕ} (hgR : g ∈ chartSub x c) (hg0 : g ≠ 0)
    (hg'R : g' ∈ chartSub x c') (hg'0 : g' ≠ 0) (hb' : b' ≠ 0)
    (hΛ : ∀ q : Cpt ξ, InChart ξ x c q → unitAt ξ q g → Λ q = Submodule.span (regAt ξ q) {b})
    (hΛ' : ∀ q : Cpt ξ, InChart ξ x c' q → unitAt ξ q g' → Λ q = Submodule.span (regAt ξ q) {b'})
    (he : (x c / x c') ^ e * g ∈ chartSub x c') :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ q : Cpt ξ, InChart ξ x c' q → unitAt ξ q g' →
      (x c / x c') ^ ((e + 1) * M) * g ^ M * b ∈ Λ q := by sorry
