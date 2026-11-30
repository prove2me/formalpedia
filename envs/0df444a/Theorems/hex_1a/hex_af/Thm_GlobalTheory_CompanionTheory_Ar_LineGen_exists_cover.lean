-- Prove2me | Theorems.hex_1a.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_LineGen_exists_cover
-- name    : GlobalTheory.CompanionTheory.Ar.LineGen.exists_cover
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:42.47303+00:00
-- url     : https://prove2.me/theorems/1aafa3a6-cf83-4e20-931b-5b7547dcc5ee
-- title:
--   Line Gen: exists cover
-- statement:
--   The Line Gen construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGlobalGenerators.lean#L85-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LineBundleGlobalGenerators.lean#L85-L111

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

theorem GlobalTheory.CompanionTheory.Ar.LineGen.exists_cover (hg : IsCptGen ξ) {U : X.Opens} {R : Subring Ω} (hP : IsPiece ξ U R) {Λ : Lat ξ Ω}
    (hΛ : Λ.IsVB 1 ⊤) :
    ∃ t : Finset (Ω × Ω), (∀ a ∈ t, a.1 ∈ R ∧ a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ ∀ q : Cpt ξ, q.1 ∈ U → unitAt ξ q a.1 →
        Λ q = Submodule.span (regAt ξ q) {a.2}) ∧
      ∀ q : Cpt ξ, q.1 ∈ U → ∃ a ∈ t, unitAt ξ q a.1 := by sorry
