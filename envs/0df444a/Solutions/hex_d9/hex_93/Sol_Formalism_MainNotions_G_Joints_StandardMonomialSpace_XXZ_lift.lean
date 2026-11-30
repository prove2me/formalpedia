-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.XXZ_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:39:29.545944+00:00
-- url     : https://prove2.me/submissions/8b42229f-acf1-4881-9c6f-259b7abe4836

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_d5.hex_15.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_PsiPl_map
import Theorems.hex_5d.hex_b9.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_PsiTan_map
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {N r K : ℕ}
    (PP : Set ((Fin (N + 1) → Fin r → ℤ) × (Fin (N + 1) → Fin K → ℤ))) :
    ∀ y ∈ Formalism.MainNotions.CovariantDegrees.XXZ (FF O) PP, ∃ x ∈ Formalism.MainNotions.CovariantDegrees.XXZ O PP, MvPolynomial.map (IsLocalRing.residue O) x = y := by
  intro y hy
  unfold Formalism.MainNotions.CovariantDegrees.XXZ at hy
  induction hy using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨q, hq, I', I'', h1, h2, rfl⟩ := hG
    refine ⟨PsiPl O q.1 I' * PsiTan O q.2 I'', Submodule.subset_span ⟨q, hq, I', I'', h1, h2, rfl⟩, ?_⟩
    rw [map_mul, PsiPl_map, PsiTan_map]
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add u v _ _ hu hv =>
    obtain ⟨x1, hx1, rfl⟩ := hu
    obtain ⟨x2, hx2, rfl⟩ := hv
    exact ⟨x1 + x2, Submodule.add_mem _ hx1 hx2, map_add _ _ _⟩
  | smul a u _ hu =>
    obtain ⟨x1, hx1, rfl⟩ := hu
    obtain ⟨a', rfl⟩ := IsLocalRing.residue_surjective a
    refine ⟨a' • x1, Submodule.smul_mem _ _ hx1, ?_⟩
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
