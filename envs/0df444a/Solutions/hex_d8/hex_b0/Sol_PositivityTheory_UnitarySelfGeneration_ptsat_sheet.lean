-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.ptsat_sheet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:53:24.52588+00:00
-- url     : https://prove2.me/submissions/a11406e3-9123-4fed-b938-84ec60ea88ea

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_f7.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexConjugationHermCompatStatement
import Definitions.hex_aa.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CMadens
import Definitions.hex_3a.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_CPtsat
import Theorems.hex_cd.hex_63.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_segre
import Theorems.hex_c3.hex_96.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_cons
import Theorems.hex_1d.hex_0c.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_mem
import Theorems.hex_8c.hex_b8.Thm_PositivityTheory_UnitarySelfGeneration_ptsat_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar.Cmp Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  {Ψ Ψ' : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (h : ∀ w, Ψ' w = star (Ψ (star w))) {y w γ} (hγ : IsSheet P Ψ' y w γ) :
    IsSheet P Ψ (star y) (star w) (star ∘ γ ∘ star) := by
  refine ⟨by simp only [Function.comp_apply, star_star, ptsat_segre, hγ.1], ?_⟩
  have ht : Tendsto (star : (Fin e → ℂ) → Fin e → ℂ) (𝓝 (star y)) (𝓝 y) := by
    simpa using (continuous_star (R := Fin e → ℂ)).tendsto (star y)
  filter_upwards [ht.eventually hγ.2] with y' hy'
  refine ⟨by simpa using hy'.1.star_star, ptsat_mem hy'.2.1, ?_⟩
  rw [ptsat_symm h, Function.comp_apply, Function.comp_apply, ptsat_segre, star_star, hy'.2.2, ptsat_cons,
    star_star]
end PositivityTheory.UnitarySelfGeneration
