-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TieFrame.exists_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:16:35.766556+00:00
-- url     : https://prove2.me/submissions/61b69905-d009-44e0-9fc9-442e9cc45867

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Theorems.hex_31.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_mem_basicOpen_iff
import Theorems.hex_01.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_TieFrame_exists_chart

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
namespace GlobalTheory.CompanionTheory.Ar.TieFrame
theorem _root_.solution (hT : CoordTie o ξ x) {c : κ} (hc : x c ≠ 0) (V : X.Opens) {q : Cpt ξ}
    (hq : InChart ξ x c q) (hV : q.1 ∈ V) :
    ∃ g ∈ chartRing o x c, unitAt ξ q g ∧ ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p g → p.1 ∈ V := by
  obtain ⟨U, h, hU, hUq, hsp, -, hran⟩ := exists_chart hT hc
  obtain ⟨f, hle, hmem⟩ := hU.exists_basicOpen_le (⟨q.1, hV⟩ : V) ((hUq q).2 hq)
  refine ⟨secVal ξ U h f, (hran _).2 ⟨f, rfl⟩, (mem_basicOpen_iff hT.gen U h q ((hUq q).2 hq) f).1 hmem,
    fun p hp hu => hle ((mem_basicOpen_iff hT.gen U h p ((hUq p).2 hp) f).2 hu)⟩
end GlobalTheory.CompanionTheory.Ar.TieFrame
