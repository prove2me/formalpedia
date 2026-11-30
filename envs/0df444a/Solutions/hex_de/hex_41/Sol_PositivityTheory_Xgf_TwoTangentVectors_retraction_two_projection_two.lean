-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.retraction_two_projection_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:45:06.034436+00:00
-- url     : https://prove2.me/submissions/e8ca6ac6-ad0f-49a2-b11a-101b1c5b5d9e

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Theorems.hex_8a.hex_c4.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_two_inclusion_two
import Theorems.hex_7e.hex_6d.Thm_P2M_PositivityTheory_Xgf_TwoTangentVectors_spec_id__5bb8923df884

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
namespace PositivityTheory.Xgf.TwoTangentVectors
theorem _root_.solution : retractionTwo x ≫ p2 x = 𝟙 _ := Over.OverMorphism.ext (by
  show spMap r2 ≫ spMap i2 = 𝟙 _
  rw [LieTangent.spec_comp, retraction_two_inclusion_two, spec_id'])
end PositivityTheory.Xgf.TwoTangentVectors
