-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.embOf_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T17:31:13.311103+00:00
-- url     : https://prove2.me/submissions/9eaecf65-b703-457d-b9ff-57dd1ef09335

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_76.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormSqEqAdaptedFrameSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [IsCMField E]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
theorem _root_.solution (s : 𝓞 E →+* ℂ) (a : 𝓞 E) : embOf s (algebraMap (𝓞 E) E a) = s a :=
  IsFractionRing.lift_algebraMap (intEmb_injective s) a
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
