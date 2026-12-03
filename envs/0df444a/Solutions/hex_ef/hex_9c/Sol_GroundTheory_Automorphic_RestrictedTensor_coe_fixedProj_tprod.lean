-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedTensor.coe_fixedProj_tprod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:30:14.851269+00:00
-- url     : https://prove2.me/submissions/deb8a6ee-2a20-4436-b770-b3a34331d9ee

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_77.hex_86.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Restricted
import Definitions.hex_29.hex_7d.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TotallyDisconnectedSpaceRestrictedProduct
import Definitions.hex_79.hex_01.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Smooth
import Theorems.hex_f5.hex_84.Thm_GroundTheory_Automorphic_RestrictedTensor_tensorRep_mulSingle_tprod
import Theorems.hex_96.hex_ad.Thm_GroundTheory_Automorphic_RestrictedTensor_mulSingle_mem_boxSubgroup
import Theorems.hex_fe.hex_d2.Thm_GroundTheory_Automorphic_RestrictedTensor_coe_restrictedTensorRep_apply
import Theorems.hex_80.hex_17.Thm_GroundTheory_Automorphic_RestrictedTensor_isOpen_boxSubgroup
import Theorems.hex_e0.hex_22.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem
import Theorems.hex_36.hex_23.Thm_GroundTheory_Automorphic_fixedProj_eq_iff
import Theorems.hex_30.hex_f2.Thm_GroundTheory_Automorphic_sub_fixedProj_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open PiTensorProduct Filter Function Module Set Topology
open scoped TensorProduct RestrictedProduct
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, TotallyDisconnectedSpace (G v)]
  {K : ∀ v, Subgroup (G v)} [hKo : Fact (∀ v, IsOpen (K v : Set (G v)))]
  [hKc : ∀ v, CompactSpace (K v)]
  {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {π : ∀ v, Representation ℂ (G v) (V v)} {ξ : ∀ v, V v}
variable (hπ : ∀ v, IsSmooth (π v)) (hξ : ∀ᶠ v in cofinite, ξ v ∈ fixedVectors (π v) (K v))
  {K' : ∀ v, Subgroup (G v)} (hK'c : ∀ v, IsCompact (K' v : Set (G v)))
  (hK'o : ∀ v, IsOpen (K' v : Set (G v))) (hK'e : ∀ᶠ v in cofinite, K' v = K v)
include hπ hξ hK'c hK'o hK'e
namespace GroundTheory.Automorphic.RestrictedTensor
theorem _root_.solution {x : ∀ v, V v} (hx : IsRestricted ξ x) :
    ((fixedProj (restrictedTensorRep π ξ hξ) (isSmooth_restrictedTensorRep hπ hξ)
      (isCompact_boxSubgroup_of_eq hK'c hK'e) (isOpen_boxSubgroup hK'o hK'e)
      ⟨tprod ℂ x, tprod_mem_restrictedTensor hx⟩ : restrictedTensor ξ) : ⨂[ℂ] v, V v) =
      tprod ℂ fun v => (fixedProj (π v) (hπ v) (hK'c v) (hK'o v) (x v) : V v) := by
  classical
  set ρW := restrictedTensorRep π ξ hξ
  set H := boxSubgroup K K'
  set y : ∀ v, V v := fun v => (fixedProj (π v) (hπ v) (hK'c v) (hK'o v) (x v) : V v)
  have hy : IsRestricted ξ y := by
    filter_upwards [show ∀ᶠ v in cofinite, x v = ξ v from hx, hξ, hK'e] with v h1 h2 h3
    simp only [y, h1]
    exact fixedProj_apply_of_mem (hπ v) (hK'c v) (hK'o v) (by rw [h3]; exact h2)
  have hyfix : (⟨tprod ℂ y, tprod_mem_restrictedTensor hy⟩ : restrictedTensor ξ) ∈
      fixedVectors ρW H := by
    intro g hg
    refine Subtype.ext ?_
    show tensorRep K π g (tprod ℂ y) = tprod ℂ y
    rw [tensorRep_tprod]
    congr 1
    funext v
    exact (fixedProj (π v) (hπ v) (hK'c v) (hK'o v) (x v)).2 _ (hg v)
  have key := (fixedProj_eq_iff (isSmooth_restrictedTensorRep hπ hξ)
    (isCompact_boxSubgroup_of_eq hK'c hK'e) (isOpen_boxSubgroup hK'o hK'e)
    (v := ⟨tprod ℂ x, tprod_mem_restrictedTensor hx⟩) (w := ⟨_, hyfix⟩)).2 ?_
  · rw [key]

  have hpw : ∀ s : Finset ι, IsRestricted ξ (s.piecewise y x) := by
    intro s
    filter_upwards [show ∀ᶠ v in cofinite, x v = ξ v from hx, hy] with v h1 h2
    by_cases hv : v ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hv, h2]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hv, h1]
  have hstep : ∀ s : Finset ι, (⟨tprod ℂ x, tprod_mem_restrictedTensor hx⟩ : restrictedTensor ξ) -
      ⟨tprod ℂ (s.piecewise y x), tprod_mem_restrictedTensor (hpw s)⟩ ∈ coinvariantsKer ρW H := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.piecewise_empty, sub_self]
      exact Submodule.zero_mem _
    | insert a s has ih =>
      have hins : (insert a s).piecewise y x = Function.update (s.piecewise y x) a (y a) := by
        funext v
        by_cases hv : v = a
        · subst hv
          rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_self _ _), Function.update_self]
        · rw [Function.update_of_ne hv]
          by_cases hvs : v ∈ s
          · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_insert_of_mem hvs),
              Finset.piecewise_eq_of_mem _ _ _ hvs]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hv, hvs]),
              Finset.piecewise_eq_of_notMem _ _ _ hvs]
      have hza : s.piecewise y x a = x a := Finset.piecewise_eq_of_notMem _ _ _ has
      set z := s.piecewise y x
      have hz : IsRestricted ξ z := hpw s

      let L : V a →ₗ[ℂ] restrictedTensor ξ :=
        LinearMap.codRestrict (restrictedTensor ξ) ((PiTensorProduct.tprod ℂ).toLinearMap z a)
          fun u => tprod_mem_restrictedTensor (hz.update a u)
      have hL : ∀ u, (L u : ⨂[ℂ] v, V v) = tprod ℂ (Function.update z a u) := fun u => rfl
      have hLco : coinvariantsKer (π a) (K' a) ≤ (coinvariantsKer ρW H).comap L := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨⟨k, hk⟩, u⟩, rfl⟩
        show L ((π a).comp (K' a).subtype ⟨k, hk⟩ u - u) ∈ coinvariantsKer ρW H
        rw [map_sub]
        change L (π a k u) - L u ∈ coinvariantsKer ρW H
        have hact : L (π a k u) = ρW (RestrictedProduct.mulSingle K a k)
            (L u) := by
          refine Subtype.ext ?_
          rw [coe_restrictedTensorRep_apply, hL, hL, tensorRep_mulSingle_tprod,
            Function.update_idem, Function.update_self]
        rw [hact]
        exact sub_mem_coinvariantsKer (mulSingle_mem_boxSubgroup hk) _
      have hmem := hLco (sub_fixedProj_mem (hπ a) (hK'c a) (hK'o a) (x a))
      rw [Submodule.mem_comap, map_sub] at hmem
      have heq : (⟨tprod ℂ x, tprod_mem_restrictedTensor hx⟩ : restrictedTensor ξ) -
          ⟨tprod ℂ ((insert a s).piecewise y x), tprod_mem_restrictedTensor (hpw _)⟩ =
          ((⟨tprod ℂ x, tprod_mem_restrictedTensor hx⟩ : restrictedTensor ξ) -
            ⟨tprod ℂ z, tprod_mem_restrictedTensor hz⟩) + (L (x a) - L (y a)) := by
        refine Subtype.ext ?_
        simp only [Submodule.coe_sub, Submodule.coe_add, hL]
        rw [hins, ← hza, Function.update_eq_self]
        abel
      rw [heq]
      exact Submodule.add_mem _ ih hmem
  set F := (isRestricted_iff_finite.1 (hx.and hy |>.mono fun v h => h.1.trans h.2.symm :
    IsRestricted y x)).toFinset
  have hFy : F.piecewise y x = y := by
    funext v
    by_cases hv : v ∈ F
    · rw [Finset.piecewise_eq_of_mem _ _ _ hv]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hv]
      simpa [F] using hv
  have := hstep F
  simp only [hFy] at this
  exact this
end GroundTheory.Automorphic.RestrictedTensor
