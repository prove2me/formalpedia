-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZuckDecOfTrace.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:46:01.5493+00:00
-- url     : https://prove2.me/submissions/a33390bf-8006-4c7d-86f8-8b7db992b2f5

import Mathlib
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_66.hex_24.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DecompositionOfTrace
import Theorems.hex_de.hex_af.Thm_GlobalTheory_CompanionTheory_ZuckDecOfTrace_exists_iso_of_eq
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckDecOfTrace
universe u
variable {O : Type u} {N : O → Type} [∀ o, AddCommGroup (N o)] [∀ o, Module ℂ (N o)]
  {Hom : ∀ a b, (N a →ₗ[ℂ] N b) → Prop}
namespace GlobalTheory.CompanionTheory.ZuckDecOfTrace
theorem _root_.solution (hc : IsLinCat N Hom) {P : Type} [DecidableEq P] {T : P → O} (hT : IsSimpleFam Hom T)
    {κ : Type} [Fintype κ] {par : κ → P} {X : O} {io : ∀ k, N (T (par k)) →ₗ[ℂ] N X}
    {pr : ∀ k, N X →ₗ[ℂ] N (T (par k))} (hd : IsDec Hom X (fun k => T (par k)) io pr) (ν : P) :
    ∃ b : Module.Basis {k // par k = ν} ℂ (homSub hc (T ν) X),
      ∀ k, ∃ θ : N (T ν) →ₗ[ℂ] N (T (par k.1)), (b k).1 = io k.1 ∘ₗ θ := by
  classical
  have hex := fun k : {k // par k = ν} => exists_iso_of_eq hc (congrArg T k.2.symm)
  choose θ θ' hθ hθ' h1 h2 using hex
  let v : {k // par k = ν} → homSub hc (T ν) X := fun k =>
    ⟨io k.1 ∘ₗ θ k, hc.comp _ _ _ _ _ (hθ k) (hd.io_hom k.1)⟩
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := hT.1 ν
    obtain ⟨x, hx⟩ := exists_ne (0 : N (T ν))
    have h3 := congrArg (fun w : homSub hc (T ν) X => θ' i (pr i.1 (w.1 x))) hg
    simp only [v, Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, Submodule.coe_zero, LinearMap.zero_apply, map_zero, LinearMap.comp_apply] at h3
    rw [Finset.sum_eq_single i] at h3
    · have e1 : pr i.1 (io i.1 (θ i x)) = θ i x := LinearMap.congr_fun (hd.pr_io i.1) _
      have e2 : θ' i (θ i x) = x := LinearMap.congr_fun (h2 i) _
      rw [e1, e2] at h3
      exact (smul_eq_zero.1 h3).resolve_right hx
    · intro k _ hk
      have e1 : pr i.1 (io k.1 (θ k x)) = 0 :=
        LinearMap.congr_fun (hd.pr_io_ne i.1 k.1 fun h => hk (Subtype.ext h.symm)) _
      rw [e1]; simp
    · simp
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro w _
    have hw : w = ∑ k, (⟨io k ∘ₗ (pr k ∘ₗ w.1), hc.comp _ _ _ _ _ (hc.comp _ _ _ _ _ w.2 (hd.pr_hom k))
        (hd.io_hom k)⟩ : homSub hc (T ν) X) := by
      apply Subtype.ext
      ext x
      have := LinearMap.congr_fun hd.sum (w.1 x)
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
      simp only [Submodule.coe_sum, LinearMap.sum_apply, LinearMap.comp_apply, this]
    rw [hw]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : par k = ν
    · obtain ⟨c, hc'⟩ := hT.2.1 ν (θ' ⟨k, hk⟩ ∘ₗ (pr k ∘ₗ w.1))
        (hc.comp _ _ _ _ _ (hc.comp _ _ _ _ _ w.2 (hd.pr_hom k)) (hθ' ⟨k, hk⟩))
      have : (⟨io k ∘ₗ (pr k ∘ₗ w.1), hc.comp _ _ _ _ _ (hc.comp _ _ _ _ _ w.2 (hd.pr_hom k))
        (hd.io_hom k)⟩ : homSub hc (T ν) X) = c • v ⟨k, hk⟩ := by
        apply Subtype.ext
        ext x
        have e1 : θ' ⟨k, hk⟩ (pr k (w.1 x)) = c • x := LinearMap.congr_fun hc' x
        have e2 : θ ⟨k, hk⟩ (θ' ⟨k, hk⟩ (pr k (w.1 x))) = pr k (w.1 x) := LinearMap.congr_fun (h1 _) _
        rw [e1] at e2
        show io k (pr k (w.1 x)) = c • io k (θ ⟨k, hk⟩ x)
        rw [← e2, map_smul, map_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · have h0 := hT.2.2 ν (par k) (Ne.symm hk) (pr k ∘ₗ w.1) (hc.comp _ _ _ _ _ w.2 (hd.pr_hom k))
      have : (⟨io k ∘ₗ (pr k ∘ₗ w.1), hc.comp _ _ _ _ _ (hc.comp _ _ _ _ _ w.2 (hd.pr_hom k))
        (hd.io_hom k)⟩ : homSub hc (T ν) X) = 0 := by
        apply Subtype.ext
        simp [h0]
      rw [this]
      exact Submodule.zero_mem _
  exact ⟨Module.Basis.mk hli hsp, fun k => ⟨θ k, by rw [Module.Basis.mk_apply]⟩⟩
end GlobalTheory.CompanionTheory.ZuckDecOfTrace
