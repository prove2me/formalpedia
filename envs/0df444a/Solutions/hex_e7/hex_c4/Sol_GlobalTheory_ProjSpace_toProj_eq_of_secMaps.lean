-- Prove2me | solution 1 for GlobalTheory.ProjSpace.toProj_eq_of_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:11.888804+00:00
-- url     : https://prove2.me/submissions/a647688b-3318-4eea-a2a1-048371ac146e

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_8d.hex_ab.Thm_GlobalTheory_ProjSpace_exists_chart_of_iSup_nonzeroLocus
import Theorems.hex_10.hex_ea.Thm_GlobalTheory_ProjSpace_toProj_eq_of_locally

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
variable {f : Y ⟶ Sp R} {s : Fin (M + 1) → L.Sec} (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
namespace GlobalTheory.ProjSpace
theorem _root_.solution {t : Fin (M + 1) → L'.Sec} (ht : ⨆ i, nonzeroLocus (t i) = ⊤)
    {w : LB.Iso L L'} (hw : ∀ j, SecMaps w (s j) (t j)) : toProj f t ht = toProj f s hs := by
  refine toProj_eq_of_locally hs ht fun y => ?_
  obtain ⟨k, hk⟩ := exists_chart_of_iSup_nonzeroLocus hs y
  obtain ⟨l, hl⟩ := exists_chart_of_iSup_nonzeroLocus ht y
  exact ⟨L'.U l ⊓ L.U k, ⟨hl, hk⟩, k, inf_le_right, l, inf_le_left, _, fun j => hw j (l, k)⟩
end GlobalTheory.ProjSpace
