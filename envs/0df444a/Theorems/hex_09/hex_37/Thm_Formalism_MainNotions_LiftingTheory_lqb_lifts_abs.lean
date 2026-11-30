-- Prove2me | Theorems.hex_09.hex_37.Thm_Formalism_MainNotions_LiftingTheory_lqb_lifts_abs
-- name    : Formalism.MainNotions.LiftingTheory.lqb_lifts_abs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:15:04.241293+00:00
-- url     : https://prove2.me/theorems/09375481-0e5f-5c5d-aa41-24b8b85940e2
-- title:
--   Lifting Theory: lqb lifts abs
-- statement:
--   The Lifting Theory construction uses the lqb lifts abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4153-L4169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4153-L4169

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Formalism.CoboundaryTransfers.Base O A} {M : ℕ}
  {D₀ D₁ : Type} [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
  {W₀ : Formalism.CoboundaryTransfers.WachMod B M D₀} {W₁ : Formalism.CoboundaryTransfers.WachMod B M D₁}

theorem Formalism.MainNotions.LiftingTheory.lqb_lifts_abs (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x))
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N) (c : O)
    (hL : Formalism.CoboundaryTransfers.Lifts (lqbS ι hX hinj hsat) c) :
    ∀ y₁ z₁, W₁.C1 y₁ z₁ → (∃ d, ι.f d = W₁.d1 y₁ z₁) →
      ∃ y z, W₁.Cocycle y z ∧ (∃ d, ι.f d = y - c • y₁) ∧ ∃ d, ι.f d = z - c • z₁ := by sorry
