-- Prove2me | solution 1 for GlobalTheory.ProjSpace.eq_toProj_of_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:30:14.827925+00:00
-- url     : https://prove2.me/submissions/8bcd576d-436b-44e9-808b-f0fdd2b94139

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_a9.hex_f6.Thm_GlobalTheory_ProjSpace_resG_secPull_coord
import Theorems.hex_8d.hex_ab.Thm_GlobalTheory_ProjSpace_exists_chart_of_iSup_nonzeroLocus
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
variable {f s}
namespace GlobalTheory.ProjSpace
theorem _root_.solution {φ : Y ⟶ PSpace R M} (hφ : φ ≫ PSpace.str R M = f)
    {w : LB.Iso ((O1 R M).pull φ) L} (hw : ∀ j, SecMaps w (secPull (coord R M j) φ) (s j)) :
    φ = toProj f s hs := by
  refine eq_toProj_of_locally hs hφ fun y => ?_
  obtain ⟨k, hk⟩ := exists_chart_of_iSup_nonzeroLocus hs y
  obtain ⟨i, hi⟩ := exists_mem_chart R M (φ y)
  have hi' : y ∈ ((O1 R M).pull φ).U fun _ => i := (pull_U (O1 R M) φ fun _ => i).ge hi
  exact ⟨L.U k ⊓ ((O1 R M).pull φ).U fun _ => i, ⟨hk, hi'⟩, k, inf_le_left, i, _, _, fun j =>
    (hw j (k, fun _ => i)).trans (congrArg (_ * ·) (resG_secPull_coord φ j (fun _ => i) inf_le_right))⟩
end GlobalTheory.ProjSpace
