-- Prove2me | solution 1 for GlobalTheory.semiAbelian_notions_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:05:27.576351+00:00
-- url     : https://prove2.me/submissions/49ad3a64-f632-4d9f-a24d-f26d58b2f2b9

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuasiCompactIffLocallyOfFinitePresentation
import Theorems.hex_46.hex_01.Thm_GlobalTheory_SemiAbelianCompare_isShortExact_of_torusExtension
import Theorems.hex_bb.hex_38.Thm_GlobalTheory_SemiAbelianCompare_isTorusExtension_iff
import Theorems.hex_5f.hex_23.Thm_GlobalTheory_SemiAbelianCompare_nonempty_torusExtension_iff
import Theorems.hex_b6.hex_0b.Thm_GlobalTheory_SemiAbelianCompare_isSemiAbelian_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G
open GlobalTheory
open SemiAbelianCompare
namespace GlobalTheory
theorem _root_.solution :
    (∀ (S : Scheme.{u}) (A : Over S) [GrpObj A],
      Semi.IsAbelianScheme A ↔ IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsAbelianScheme A) ∧
    (∀ (k : Type u) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G]
      (X : Type u) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
      (B : Over (Spec (CommRingCat.of k))) [GrpObj B]
      (i : Semi.splitTorus (Spec (CommRingCat.of k)) X ⟶ G) (q : G ⟶ B),
      (Semi.IsAbelianScheme B ∧ IsMonHom q ∧ Flat q.left ∧ Surjective q.left ∧
          QuasiCompact q.left ∧ IsMonHom i ∧ IsPullback i (toUnit _) q (η : 𝟙_ _ ⟶ B)) ↔
        (IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsAbelianScheme B ∧ IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsShortExact i q)) ∧
    (∀ (k : Type u) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G],
      IsCommMonObj G ∧ Nonempty (Semi.TorusExtension G) ↔ IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsTorusExtension G) ∧
    (∀ (k : Type) [Field k] (G : Over (Spec (CommRingCat.of k))) [GrpObj G],
      Nonempty (Semi.TorusExtension G) ↔ IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsTorusExtension G) ∧
    (∀ (S : Scheme.{u}) (G : Over S) [GrpObj G],
      Semi.IsSemiAbelian G ↔ IndefiniteRowSideFullHecke.SemiAbelianSchemes.IsSemiAbelianScheme G) := by
  refine ⟨fun _ A _ => isAbelianScheme_iff A, fun k _ G _ X _ _ _ B _ i q => ⟨?_, ?_⟩,
    fun _ _ G _ => isTorusExtension_iff G, fun _ _ G _ => nonempty_torusExtension_iff G,
    fun _ G _ => isSemiAbelian_iff G⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
    exact isShortExact_of_torusExtension ⟨X, B, h₁, q, h₂, h₃, h₄, h₅, i, h₆, h₇⟩
  · rintro ⟨hB, h⟩
    let E := torusExtensionOfIsShortExact hB h
    exact ⟨E.isAbelian, E.q_hom, E.q_flat, E.q_surjective, E.q_quasiCompact, E.i_hom, E.isKernel⟩
end GlobalTheory
