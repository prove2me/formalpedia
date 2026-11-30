-- Prove2me | Theorems.hex_29.hex_d4.Thm_GlobalTheory_ZJ_exists_reduced_fibre_localRing
-- name    : GlobalTheory.ZJ.exists_reduced_fibre_localRing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:32:56.060271+00:00
-- url     : https://prove2.me/theorems/29d49026-266f-5a52-aa60-919914586151
-- title:
--   ZJ: exists reduced fibre local Ring
-- statement:
--   The ZJ construction uses the exists reduced fibre local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L57-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ClassicalPointEqOfReductionCoords.lean#L57-L116

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_85.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgHomEqOfReductionEqOfCoordsEq
import Definitions.hex_e2.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointEqOfReductionCoords
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ

theorem GlobalTheory.ZJ.exists_reduced_fibre_localRing {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.Smooth O B] (s : B →ₐ[O] O) :
    ∃ (L : Type) (_ : CommRing L) (_ : IsLocalRing L) (_ : _root_.IsReduced L) (π : B →+* L)
      (κ : IsLocalRing.ResidueField O →+* L) (ε : L →+* IsLocalRing.ResidueField O),
      π.comp (algebraMap O B) = κ.comp (IsLocalRing.residue O) ∧
      ε.comp π = (IsLocalRing.residue O).comp s ∧ (∀ x, ε (κ x) = x) ∧ (∀ x, ε x ≠ 0 → IsUnit x) ∧
      ∀ (I : Ideal B) (b : B), π b ∈ I.map π → ∃ t : B, IsUnit (s t) ∧
        t * b ∈ I ⊔ (IsLocalRing.maximalIdeal O).map (algebraMap O B) := by sorry
