-- Prove2me | solution 1 for GlobalTheory.closure_range_algebraMap_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:37:34.521826+00:00
-- url     : https://prove2.me/submissions/5100febe-a2e8-4343-b9f3-8aef7ef4f2a0

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_e8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldGeneratedSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A : Type} [CommRing A] (p : Ideal A) [p.IsPrime] :
    Subfield.closure (Set.range (algebraMap A p.ResidueField)) = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  have hs : algebraMap A p.ResidueField s ≠ 0 := by
    rw [Ne, IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]
    exact fun h => (IsLocalRing.mem_maximalIdeal _).mp h
      ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p s).mpr s.2)
  have key : IsLocalRing.residue (Localization.AtPrime p) (IsLocalization.mk' _ a s) =
      algebraMap A p.ResidueField a / algebraMap A p.ResidueField s := by
    rw [eq_div_iff hs]
    simp only [IsScalarTower.algebraMap_apply A (Localization.AtPrime p) p.ResidueField,
      IsLocalRing.ResidueField.algebraMap_eq, ← map_mul, IsLocalization.mk'_spec]
  rw [key]
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨s, rfl⟩)
end GlobalTheory
