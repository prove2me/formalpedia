-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.dc_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:19.21717+00:00
-- url     : https://prove2.me/submissions/2059dd7e-15fd-44de-8e05-a1fa84c6eb45

import Definitions.hex_73.hex_b6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompB
import Definitions.hex_d4.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwine
import Definitions.hex_5d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DecompC
import Theorems.hex_eb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_dc_aeval_intertwine
import Theorems.hex_a5.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_dc_aeval_eigen
import Theorems.hex_be.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_exists_khw
import Theorems.hex_79.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_starProjection_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {Xs Ys : Type*} [NormedAddCommGroup Xs] [InnerProductSpace ℂ Xs] [AddCommGroup Ys] [Module ℂ Ys]
    {A : Fin n → Fin n → Module.End ℂ Xs} {B : Fin n → Fin n → Module.End ℂ Ys}
    (hA : IsGlRep A) (hU : IsKUnitary ε A)
    {LX : Submodule ℂ Xs} (hLfd : FiniteDimensional ℂ LX) (hLk : IsKStableSub ε A LX)
    {S0 : Submodule ℂ Ys} (hS0fd : FiniteDimensional ℂ S0) (hS0k : IsKStableSub ε B S0)
    (ψ0 : Ys →ₗ[ℂ] Xs) (hψ0 : ∀ a b, ε a = ε b → ∀ y, ψ0 (B a b y) = A a b (ψ0 y))
    (p : Fin n → ℂ[X]) (hp : ∀ c, ∀ y ∈ S0, aeval (B c c) (p c) y = 0)
    (hgood : ∀ y ∈ S0, ∀ z ∈ LX, ψ0 y - z ∈ LXᗮ → ψ0 y - z ≠ 0 → ∀ μ : Fin n → ℝ,
      (∀ c, (p c).eval (μ c : ℂ) = 0) → IsKHWVec ε A μ (ψ0 y - z) → False) :
    ∀ y ∈ S0, ψ0 y ∈ LX := by
  classical
  haveI : CompleteSpace LX := FiniteDimensional.complete ℂ LX
  have hcomm := fun a b (hab : ε a = ε b) x => starProjection_comm (S := LX) hU hLk hab x
  let ψ : Ys →ₗ[ℂ] Xs := ψ0 - (LX.starProjection : Xs →ₗ[ℂ] Xs) ∘ₗ ψ0
  have hψ : ∀ y, ψ y = ψ0 y - LX.starProjection (ψ0 y) := fun y => rfl
  have hψi : ∀ a b, ε a = ε b → ∀ y, ψ (B a b y) = A a b (ψ y) := by
    intro a b hab y
    rw [hψ, hψ, hψ0 a b hab, hcomm a b hab, map_sub]
  have hRfd : FiniteDimensional ℂ (S0.map ψ) := inferInstance
  have hRk : IsKStableSub ε A (S0.map ψ) := by
    intro a b hab x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨_, hS0k a b hab y hy, hψi a b hab y⟩
  have hR : S0.map ψ = ⊥ := by
    by_contra hne
    obtain ⟨w, hwR, hw0, μ, hμ⟩ := exists_khw hA hU hRfd hRk hne
    obtain ⟨y, hy, rfl⟩ := hwR
    refine hgood y hy _ (Submodule.starProjection_apply_mem _ _)
      (Submodule.sub_starProjection_mem_orthogonal _) hw0 μ (fun c => ?_) hμ
    have h1 := dc_aeval_intertwine ψ (B c c) (A c c) (hψi c c rfl) (p c) y
    rw [hp c y hy, map_zero, dc_aeval_eigen (hμ.1 c)] at h1
    exact (smul_eq_zero.mp h1.symm).resolve_right hw0
  intro y hy
  have h0 : ψ y = 0 := by
    have : ψ y ∈ S0.map ψ := ⟨y, hy, rfl⟩
    rw [hR] at this
    exact this
  rw [hψ, sub_eq_zero] at h0
  rw [h0]
  exact Submodule.starProjection_apply_mem _ _
end ReciprocityTheory.ChartRestriction.DS
