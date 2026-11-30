-- Prove2me | Theorems.hex_43.hex_36.Thm_GlobalTheory_StrictPull_exists_isPullDeg_of_strict
-- name    : GlobalTheory.StrictPull.exists_isPullDeg_of_strict
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:31:31.646075+00:00
-- url     : https://prove2.me/theorems/4336074f-9c75-5445-ba96-c4f92ad40833
-- title:
--   Strict Pull: exists is Pull Deg of strict
-- statement:
--   The Strict Pull construction uses the exists is Pull Deg of strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPullbackDegPreStrictLineBundleIso.lean#L19-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsPullbackDegPreStrictLineBundleIso.lean#L19-L85

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_97.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProjBySmoothIsProperGeometricallyIntegral
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open TopologicalSpace
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData GlobalTheory.DegPull
open GlobalTheory GlobalTheory.StrictPull

theorem GlobalTheory.StrictPull.exists_isPullDeg_of_strict (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
    (φ : R →+* R') (D : DegPre R) (W : (Spec (CommRingCat.of R)).Opens) (hW : Nonempty (PsiOn D W))
    (hη : (specOf φ).base (genericPoint (Spec (CommRingCat.of R'))) ∈ W)
    (P' : PolAV (Spec (CommRingCat.of R'))) (F : P'.A.left ⟶ D.P.A.left)
    (gp : IsGrpPullback P'.A D.P.A (specOf φ) F) (w : LB.Iso P'.L (D.P.L.pull F)) (hw : w.IsGen) (hs : Strict w) :
    ∃ (D' : DegPre R') (hD : IsPullDeg φ D D'), D'.P.g = P'.g ∧ Strict hD.w := by sorry
