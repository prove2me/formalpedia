-- Prove2me | Theorems.hex_0e.hex_3b.Thm_GlobalTheory_ProjSpace_toProj_eq_comp_of_locally
-- name    : GlobalTheory.ProjSpace.toProj_eq_comp_of_locally
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:33:44.375247+00:00
-- url     : https://prove2.me/theorems/0e3b6e71-0be8-40bf-8d02-29b2a2cc7c2c
-- title:
--   Proj Space: to Proj eq comp of locally
-- statement:
--   The Proj Space construction uses the to Proj eq comp of locally property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L286-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L286-L305

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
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

theorem GlobalTheory.ProjSpace.toProj_eq_comp_of_locally (g : Z ⟶ Y) {B : LB Z} {t : Fin (M + 1) → B.Sec}
    (ht : ⨆ i, nonzeroLocus (t i) = ⊤)
    (H : ∀ z : Z, ∃ (W : Z.Opens) (_ : z ∈ W) (k : L.ι) (hk : W ≤ g ⁻¹ᵁ L.U k) (l : B.ι) (hl : W ≤ B.U l)
      (u : Γ(Z, W)), ∀ j, resG Z hl ((t j).f l) = u * (g.appLE _ W hk).hom ((s j).f k)) :
    toProj (g ≫ f) t ht = g ≫ toProj f s hs := by sorry
