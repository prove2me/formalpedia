-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.differential_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:22:08.031805+00:00
-- url     : https://prove2.me/submissions/0dbeb510-9e50-44b7-adec-dd9541d2aa83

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
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : Formalism.CoboundaryTransfers.WachMod B M D₁) (c : O) (y z y' z' : D₁) :
    W.d1 (c • y - y') (c • z - z') = c • W.d1 y z - W.d1 y' z' := by
  unfold Formalism.CoboundaryTransfers.WachMod.d1
  rw [map_sub, map_sub, map_smul, map_smul, smul_sub, smul_sub, smul_sub]
  abel
end Formalism.MainNotions.LiftingTheory
