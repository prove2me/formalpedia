-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.finalA_wt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:09:35.872046+00:00
-- url     : https://prove2.me/submissions/767e571d-9fea-45fd-89c0-ddbdd6723f71

import Definitions.hex_e3.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_VNormSqLowKSubRootLt
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
import Definitions.hex_2e.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalA
import Theorems.hex_58.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_kUnit_diag_comm
import Theorems.hex_f3.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_kUnit_eig_real
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsKUnitary ε E) (S : Submodule ℂ M) [FiniteDimensional ℂ S]
    (hS : ∀ c, ∀ v ∈ S, E c c v ∈ S) (f : S →ₗ[ℂ] M)
    (hf : ∀ (ν : Fin n → ℝ) (s : S), (∀ c, E c c (s : M) = (ν c : ℂ) • (s : M)) →
      ∀ c, E c c (f s) = (ν c : ℂ) • f s)
    {y : M} (hy : y ∈ LinearMap.range f) (hy0 : y ≠ 0) {μ : Fin n → ℝ}
    (hμ : ∀ c, E c c y = (μ c : ℂ) • y) :
    ∃ s ∈ S, s ≠ 0 ∧ ∀ c, E c c s = (μ c : ℂ) • s := by
  classical
  by_contra hno
  push_neg at hno
  let T : Fin n → Module.End ℂ S := fun c => (E c c).restrict (hS c)
  have hTs : ∀ c, (T c).IsSymmetric := by
    intro c x z
    exact hU c c rfl (x : M) (z : M)
  have hcomm : Pairwise (Function.onFun Commute T) := by
    intro a c _
    exact LinearMap.ext fun x => Subtype.ext (kUnit_diag_comm hE a c (x : M))
  have htop := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hTs hcomm
  have hle : ∀ χ : Fin n → ℂ, (⨅ c, Module.End.eigenspace (T c) (χ c)).map f ≤ (ℂ ∙ y)ᗮ := by
    intro χ
    rintro _ ⟨x, hx, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    by_cases hx0 : x = 0
    · rw [hx0, map_zero, inner_zero_right]
    have hxc : ∀ c, E c c (x : M) = χ c • (x : M) := by
      intro c
      have h1 := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx c)
      exact congrArg Subtype.val h1
    have hx0' : (x : M) ≠ 0 := fun h => hx0 (Subtype.ext h)
    have hreal : ∀ c, χ c = (((χ c).re : ℝ) : ℂ) := fun c => kUnit_eig_real hU hx0' (hxc c)
    have hxν : ∀ c, E c c (x : M) = ((((χ c).re : ℝ)) : ℂ) • (x : M) := fun c =>
      (hxc c).trans (congrArg (· • (x : M)) (hreal c))
    obtain ⟨c, hc⟩ := hno (x : M) x.2 hx0'
    have hfx : E c c (f x) = (((χ c).re : ℝ) : ℂ) • f x := hf (fun c => (χ c).re) x hxν c
    have hne : (χ c).re ≠ μ c := fun h => hc (by rw [hxν c, h])
    have h1 := hU c c rfl y (f x)
    rw [hμ c, hfx, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
    have h2 : ((μ c : ℂ) - (((χ c).re : ℝ) : ℂ)) * inner ℂ y (f x) = 0 := by
      rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h)).symm hne
    · exact h
  have hR : LinearMap.range f ≤ (ℂ ∙ y)ᗮ := by
    rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
    exact iSup_le hle
  exact hy0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal_singleton_iff_inner_right).mp (hR hy)))
end ReciprocityTheory.ChartRestriction.DS
