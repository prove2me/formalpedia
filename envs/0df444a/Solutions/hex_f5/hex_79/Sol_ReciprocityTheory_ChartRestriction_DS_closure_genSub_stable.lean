-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.closure_genSub_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:30:52.906272+00:00
-- url     : https://prove2.me/submissions/471cbfb6-8570-41d7-b11f-f21c2cbdff34

import Definitions.hex_b8.hex_e4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Analytic
import Definitions.hex_1e.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ClosureK
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_97.hex_96.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ExistsExpEqOfMemKset
import Definitions.hex_a3.hex_eb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Closure
import Theorems.hex_97.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_closure_mapsTo_of_genSub
import Theorems.hex_f8.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_closure_inUJ_of_mem_Kset
import Theorems.hex_8d.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_exp_apply_mem_topologicalClosure
import Theorems.hex_7e.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_exists_exp_eq_of_mem_Kset
import Theorems.hex_03.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_exp_inK_apply_mem_closure
import Theorems.hex_15.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_polar_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    {V : Submodule ℂ D} (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) {c : ℝ}
    (hc : ∀ v ∈ V, casimir E v = (c : ℂ) • v) :
    ∀ g ∈ UJset ε, ∀ x ∈ ((genSub E V).map D.subtype).topologicalClosure,
      σ g x ∈ ((genSub E V).map D.subtype).topologicalClosure := by
  intro g hg x hx
  obtain ⟨k, hk, Y, hY, hgk⟩ := polar_UJ hg
  have hkU : k ∈ UJset ε := closure_inUJ_of_mem_Kset hk
  have h1 : k.conjTranspose * k = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hk.1
  have h2 : k * k.conjTranspose = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hk.1
  have hEq : k.conjTranspose * g = NormedSpace.exp Y := by
    rw [hgk, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hkg : k.conjTranspose * g ∈ UJset ε := by
    have hg' : g.conjTranspose * Jm ε * g = Jm ε := hg
    show (k.conjTranspose * g).conjTranspose * Jm ε * (k.conjTranspose * g) = Jm ε
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc g.conjTranspose * k * Jm ε * (k.conjTranspose * g)
        = g.conjTranspose * (k * Jm ε) * k.conjTranspose * g := by simp only [Matrix.mul_assoc]
      _ = g.conjTranspose * (Jm ε * k) * k.conjTranspose * g := by rw [hk.2]
      _ = g.conjTranspose * Jm ε * (k * k.conjTranspose) * g := by simp only [Matrix.mul_assoc]
      _ = Jm ε := by rw [h2, Matrix.mul_one, hg']
  have hσg : σ g = (σ k).comp (σ (k.conjTranspose * g)) := by
    have h3 := hσ.1.2 k hkU _ hkg
    rwa [← Matrix.mul_assoc, h2, Matrix.one_mul] at h3
  have hs1 : σ (NormedSpace.exp Y) x ∈ ((genSub E V).map D.subtype).topologicalClosure :=
    closure_mapsTo_of_genSub _ (fun v hv => exp_apply_mem_topologicalClosure hσ hD hVf hVK hc hY hv) hx
  obtain ⟨Z, hZ, hZe⟩ := exists_exp_eq_of_mem_Kset hk
  have hs2 : ∀ y ∈ ((genSub E V).map D.subtype).topologicalClosure,
      σ k y ∈ ((genSub E V).map D.subtype).topologicalClosure := fun y hy =>
    closure_mapsTo_of_genSub _ (fun v hv => by
      rw [← hZe]
      exact exp_inK_apply_mem_closure hσ hD hVf hVK hZ hv) hy
  rw [hσg, ContinuousLinearMap.comp_apply, hEq]
  exact hs2 _ hs1
end ReciprocityTheory.ChartRestriction.DS
