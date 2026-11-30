-- Prove2me | Theorems.hex_04.hex_fe.Thm_GlobalTheory_WeightScale_ptOver_congr
-- name    : GlobalTheory.WeightScale.ptOver_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:21:45.094132+00:00
-- url     : https://prove2.me/theorems/04fe89c7-4a08-5a02-a19b-36f786b24271
-- title:
--   Weight Scale: pt Over congr
-- statement:
--   The Weight Scale construction uses the pt Over congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrrelevantLeMapScaleGraded.lean#L126-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrrelevantLeMapScaleGraded.lean#L126-L129

import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
noncomputable section
open GlobalTheory GlobalTheory.WeightScale
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {u : R} (hu : IsUnit u)
  (hW : curve u W = W)
omit hu hW

theorem GlobalTheory.WeightScale.ptOver_congr {A : Type} [CommRing A] [Algebra R A] {P Q : Fin 3 → A}
    {hP : IsUnimodularSol (W.baseChange A) P} {hQ : IsUnimodularSol (W.baseChange A) Q}
    (e : P = Q) : ptOver W P hP = ptOver W Q hQ := by sorry
