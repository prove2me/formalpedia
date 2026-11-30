-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieFrame.exists_frame_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:42:27.338147+00:00
-- url     : https://prove2.me/submissions/afebb458-eeed-455f-a750-c0557da834e6

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_c5.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_basic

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TieFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.TieFrame
theorem _root_.solution (hT : CoordTie o ξ x) {L : Lat ξ E} {r : ℕ} (hVB : L.IsVB r ⊤) {c : κ}
    {p₀ : Cpt ξ} (hp₀ : InChart ξ x c p₀) :
    ∃ g ∈ chartRing o x c, ∃ b : Fin r → E, unitAt ξ p₀ g ∧ Submodule.span Ω (Set.range b) = ⊤ ∧
      ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p g → L.IsFrameAt b p := by
  obtain ⟨V, hV, b, hb, hfr⟩ := hVB p₀ (Set.mem_univ _)
  obtain ⟨g, hg, hu, hgV⟩ := exists_basic hT hp₀.1 V hp₀ hV
  exact ⟨g, hg, b, hu, hb, fun p hp hup => hfr p (Set.mem_univ _) (hgV p hp hup)⟩
end GlobalTheory.CompanionTheory.Ar.TieFrame
