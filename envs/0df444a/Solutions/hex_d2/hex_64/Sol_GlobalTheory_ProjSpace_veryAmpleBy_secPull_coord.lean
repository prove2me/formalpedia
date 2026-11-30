-- Prove2me | solution 1 for GlobalTheory.ProjSpace.veryAmpleBy_secPull_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:57.828808+00:00
-- url     : https://prove2.me/submissions/afe52bfa-6879-47a7-8f9c-f1ee12e77044

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_d5.hex_6d.Thm_GlobalTheory_ProjSpace_toProj_secPull_coord
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_coord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}
namespace GlobalTheory.ProjSpace
theorem _root_.solution (φ : Y ⟶ PSpace R M) [IsClosedImmersion φ] :
    VeryAmpleBy (φ ≫ PSpace.str R M) ((O1 R M).pull φ) fun i => secPull (coord R M i) φ :=
  (veryAmpleBy_iff _ _).2 ⟨iSup_nonzeroLocus_secPull (iSup_nonzeroLocus_coord R M) φ, by
    rwa [toProj_secPull_coord]⟩
end GlobalTheory.ProjSpace
