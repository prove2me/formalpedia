-- Prove2me | solution 1 for GlobalTheory.PsiCoordLocal.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:45.703032+00:00
-- url     : https://prove2.me/submissions/e9b361bd-5000-4096-bfa2-181fed1b8ece

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_PsiCoordLocal_toOpen_top_bijective
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_PsiCoordLocal_generic_le
import Theorems.hex_ba.hex_af.Thm_GlobalTheory_PsiCoordLocal_psiUnitOn_zero
import Theorems.hex_5f.hex_b4.Thm_GlobalTheory_PsiCoordLocal_ne_zero_of_coord
import Theorems.hex_9d.hex_13.Thm_GlobalTheory_PsiCoordLocal_exists_unit_of_coord
import Theorems.hex_b2.hex_b1.Thm_GlobalTheory_PsiCoordLocal_not_mem_of_coord
import Theorems.hex_93.hex_e4.Thm_GlobalTheory_PsiCoordLocal_exists_chart_top
import Theorems.hex_93.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_exists_chart_top
import Theorems.hex_95.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_chart_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PsiCoordLocal
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
variable {D χ}
namespace GlobalTheory.PsiCoordLocal
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R] (Dg : DegData R (maximalIdeal R)), IsIntegrallyClosed R → ∀ χ, (∃ r, PsiCoord Dg.toPre χ r ∧ r ≠ 0 ∧ (χ ≠ 0 → r ∈ maximalIdeal R) ∧ (χ = 0 → IsUnit r)) ∧ (∀ r r', PsiCoord Dg.toPre χ r → PsiCoord Dg.toPre χ r' → ∃ u : Rˣ, r' = u * r) ∧ ∀ (W : Set (Sp R)) (𝔭 : PrimeSpectrum R), IsOpen W → 𝔭 ∈ W → PsiUnitOn Dg.toPre χ W → ∀ r, PsiCoord Dg.toPre χ r → r ∉ 𝔭.asIdeal := by
  intro R _ _ _ _ Dg _ χ
  refine ⟨?_, fun _ _ => exists_unit_of_coord, fun _ _ hW hp hU _ => not_mem_of_coord hW hp hU⟩
  obtain ⟨j, hj⟩ := exists_chart_top Dg.toPre χ
  have h := generic_le Dg.toPre χ j hj
  by_cases hχ : χ = 0
  · subst hχ
    have hU := psiUnitOn_zero Dg.toPre Dg.tau_bimult
    obtain ⟨s, -, e⟩ := hU j ⊤ (isAffineOpen_top _) (Set.subset_univ _) hj h
    obtain ⟨r, rfl⟩ := toOpen_top_bijective.2 s
    have hr : PsiCoord Dg.toPre 0 r := ⟨j, hj, h, e⟩
    exact ⟨r, hr, ne_zero_of_coord hr, fun h => absurd rfl h, fun _ =>
      IsLocalRing.notMem_maximalIdeal.1 (not_mem_of_coord (𝔭 := closedPoint R) isOpen_univ trivial hU hr)⟩
  · obtain ⟨s, hs, e⟩ := Dg.psi_pos χ hχ j ⊤ (isAffineOpen_top _) hj h
    obtain ⟨r, hm, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ toOpen_top_bijective.2).1 hs
    have hr : PsiCoord Dg.toPre χ r := ⟨j, hj, h, e⟩
    exact ⟨r, hr, ne_zero_of_coord hr, fun _ => hm, fun h => absurd h hχ⟩
end GlobalTheory.PsiCoordLocal
