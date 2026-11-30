-- Prove2me | solution 1 for GlobalTheory.ArcDictModel.subsingleton_secFn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:55:58.75113+00:00
-- url     : https://prove2.me/submissions/221aed98-93ac-499b-b770-5d8fe2014a4e

import Mathlib
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_AnalyticTorusPointBaseEqHolUnifEx
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_a9.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyOfFrameValues
import Theorems.hex_c0.hex_fa.Thm_GlobalTheory_GtDict_IsFamFn_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcDictModel
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HostModel
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.ArcDictModel
theorem _root_.solution : Subsingleton d.SecFn := ⟨fun ⟨f, hf⟩ ⟨g, hg⟩ => by
  obtain rfl : @f = @g := by
    funext j hj α
    exact Equiv.ext fun s => Subtype.ext (GtDict.IsFamFn.unique d (hf j α s) (hg j α s))
  rfl⟩
end GlobalTheory.ArcDictModel
