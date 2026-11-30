-- Prove2me | Theorems.hex_27.hex_e7.Thm_GlobalTheory_ProjSpace_toProj_spec
-- name    : GlobalTheory.ProjSpace.toProj_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:12:15.961363+00:00
-- url     : https://prove2.me/theorems/27e79d9d-1428-56ce-9378-3ce7ad6b478f
-- title:
--   Proj Space: to Proj spec
-- statement:
--   The Proj Space construction uses the to Proj spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L484-L512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverMorphismRestrictOfRelAmple.lean#L484-L512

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

theorem GlobalTheory.ProjSpace.toProj_spec (f : Y ⟶ Sp R) (s : Fin (M + 1) → L.Sec) (hs : ⨆ i, nonzeroLocus (s i) = ⊤) :
    toProj f s hs ≫ PSpace.str R M = f ∧
    (∃ h : ∀ i, toProj f s hs ⁻¹ᵁ Proj.basicOpen (grading R M) (X i) = nonzeroLocus (s i),
      ∀ i j k, resG Y (inf_le_right : nonzeroLocus (s i) ⊓ L.U k ≤ L.U k) ((s j).f k) =
        resG Y inf_le_left (((toProj f s hs).appLE (chart R M i) _ (h i).ge).hom (ratio R M i j)) *
          resG Y inf_le_right ((s i).f k)) ∧
    (∃! w : LB.Iso ((O1 R M).pull (toProj f s hs)) L,
      w.IsGen ∧ ∀ j, SecMaps w (secPull (coord R M j) (toProj f s hs)) (s j)) ∧
    (∀ (φ : Y ⟶ PSpace R M) (w : LB.Iso ((O1 R M).pull φ) L), φ ≫ PSpace.str R M = f →
      (∀ j, SecMaps w (secPull (coord R M j) φ) (s j)) → φ = toProj f s hs) ∧
    (∀ u : Γ(Y, ⊤)ˣ, ∃ hu : ⨆ i, nonzeroLocus (secScale u.val (s i)) = ⊤,
      toProj f (fun i => secScale u.val (s i)) hu = toProj f s hs) ∧
    (∀ (B : LB Y) (t : Fin (M + 1) → B.Sec) (w : LB.Iso L B), L.IsLB → B.IsLB →
      (∀ j, SecMaps w (s j) (t j)) → ∃ ht : ⨆ i, nonzeroLocus (t i) = ⊤, toProj f t ht = toProj f s hs) ∧
    (∀ (T : Scheme.{0}) (g : T ⟶ Y), ∃ hg : ⨆ i, nonzeroLocus (secPull (s i) g) = ⊤,
      toProj (g ≫ f) (fun i => secPull (s i) g) hg = g ≫ toProj f s hs) ∧
    (IsClosedImmersion (toProj f s hs) ↔ VeryAmpleBy f L s) ∧
    ∀ P : PolAV (Sp R), IsProjOver P.A.hom := by sorry
