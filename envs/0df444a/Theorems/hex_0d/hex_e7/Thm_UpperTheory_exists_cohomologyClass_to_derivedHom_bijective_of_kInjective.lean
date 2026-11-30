-- Prove2me | Theorems.hex_0d.hex_e7.Thm_UpperTheory_exists_cohomologyClass_to_derivedHom_bijective_of_kInjective
-- name    : UpperTheory.exists_cohomologyClass_to_derivedHom_bijective_of_kInjective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:57:36.902775+00:00
-- url     : https://prove2.me/theorems/0de70f9d-a554-5585-9e85-cea89a0809cc
-- title:
--   Upper Theory: exists cohomology Class to derived Hom bijective of k Injective
-- statement:
--   The Upper Theory construction uses the exists cohomology Class to derived Hom bijective of k Injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsCohomologyClassToDerivedHomBijectiveOfKInj.lean#L8-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsCohomologyClassToDerivedHomBijectiveOfKInj.lean#L8-L59

import Mathlib
import Definitions.hex_b2.hex_f8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CompLeft
import Definitions.hex_e1.hex_49.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExtFreeEtaleSheafYoneda
import Definitions.hex_e8.hex_95.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsCohomologyClassToDerivedHomBijectiveOfKInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafGhostCut UpperTheory.Et.Loc

theorem UpperTheory.exists_cohomologyClass_to_derivedHom_bijective_of_kInjective :
    ∀ (q : ℕ) (B : Scheme.{0}) (I : Cx (ZMod q)), ∃ l : ∀ (C : B.Etale ⥤ Cx (ZMod q)) (h : ∀ n, Presheaf.IsSheaf (EtTop B) (TP C I n)) (U : B.Etale) (n : ℤ), CohomologyClass (C.obj U) I n → ((OU B q).obj U ⟶ (CategoryTheory.shiftFunctor _ n).obj (DerivedCategory.Q.obj (TC C I h))), (∀ C h, (TC C I h).IsKInjective → ∀ U n, Function.Bijective (l C h U n)) ∧ (∀ C h (U U' : B.Etale) (a : U' ⟶ U) n x, l C h U' n (cpre (Cocycle.ofHom (C.map a)) I n n (zero_add n) x) = (OU B q).map a ≫ l C h U n x) ∧ ∀ (C C' : B.Etale ⥤ Cx (ZMod q)) h h' (φ : C' ⟶ C) U n x, l C' h' U n (cpre (Cocycle.ofHom (φ.app U)) I n n (zero_add n) x) = l C h U n x ≫ (CategoryTheory.shiftFunctor _ n).map (DerivedCategory.Q.map (TM φ I h h')) := by sorry
