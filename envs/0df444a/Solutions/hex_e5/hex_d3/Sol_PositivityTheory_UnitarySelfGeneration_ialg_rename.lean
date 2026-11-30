-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.ialg_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:06:50.375972+00:00
-- url     : https://prove2.me/submissions/f1985b48-4512-469c-bd9e-314570f3a93b

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_a0.hex_97.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_IAlgebra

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
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {κ : K → K'}
    {v : (Σ k, ι k) → Σ k, ι' k} (hv : IsBlockMap κ v) {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    IsMultiHomog (rename v f : MRing ι') (Function.extend κ a 0) := by
  classical
  intro m' hm' k'
  rw [support_rename_of_injective hv.2.1] at hm'
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
  by_cases hk : ∃ k, κ k = k'
  · obtain ⟨k, rfl⟩ := hk
    rw [hv.1.extend_apply, ← hf m hm k]
    have hc : ∀ i : ι k, ∃ j : ι' (κ k), v ⟨k, i⟩ = ⟨κ k, j⟩ := by
      intro i
      have h1 := hv.2.2.1 ⟨k, i⟩
      generalize v ⟨k, i⟩ = q at h1
      obtain ⟨k₁, j⟩ := q
      obtain rfl : k₁ = κ k := h1
      exact ⟨j, rfl⟩
    choose e he using hc
    have hb : Function.Bijective e := by
      constructor
      · intro i i' h
        have : v ⟨k, i⟩ = v ⟨k, i'⟩ := by rw [he, he, h]
        exact sigma_mk_injective (β := ι) (hv.2.1 this)
      · intro j
        obtain ⟨⟨k₀, i⟩, hq⟩ := hv.2.2.2 ⟨κ k, j⟩ ⟨k, rfl⟩
        have hk : κ k₀ = κ k := by
          have := hv.2.2.1 ⟨k₀, i⟩
          rw [hq] at this
          exact this.symm
        obtain rfl := hv.1 hk
        exact ⟨i, sigma_mk_injective (β := ι') ((he i).symm.trans hq)⟩
    refine (Fintype.sum_bijective e hb _ _ fun i => ?_).symm
    rw [← he, Finsupp.mapDomain_apply hv.2.1]
  · rw [Function.extend_apply' _ _ _ hk]
    refine Finset.sum_eq_zero fun i _ => Finsupp.mapDomain_notin_range _ _ ?_
    rintro ⟨p, hp⟩
    refine hk ⟨p.1, ?_⟩
    rw [← hv.2.2.1 p, hp]
end PositivityTheory.UnitarySelfGeneration
