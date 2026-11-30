-- Prove2me | Theorems.hex_15.hex_da.Thm_Formalism_MainNotions_LiftingTheory_lqb_coker
-- name    : Formalism.MainNotions.LiftingTheory.lqb_coker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:14:46.788153+00:00
-- url     : https://prove2.me/theorems/15da3654-d0c5-548d-944e-ebbb60ce6ade
-- title:
--   Lifting Theory: lqb coker
-- statement:
--   The Lifting Theory construction uses the lqb coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4081-L4085
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L4081-L4085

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

theorem Formalism.MainNotions.LiftingTheory.lqb_coker (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x))
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N) :
    Formalism.CoboundaryTransfers.CokerKilled (lqbS ι hX hinj hsat) 0 := by sorry
