-- Prove2me | solution 1 for DepthOneCSS.kernel_z
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:05:13.514022+00:00
-- url     : https://prove2.me/submissions/e6448bb6-54c8-42cd-a1a9-419eaabe401d

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling
import Theorems.hex_45.hex_ef.Thm_DepthOneCSS_eq_11_12

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

section aux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma dp_refl :
    (dotProductBilin (ZMod 2) (ZMod 2) : BVec ι →ₗ[ZMod 2] BVec ι →ₗ[ZMod 2] ZMod 2).IsRefl := by
  intro x y h
  simpa [dotProduct_comm] using h

private lemma dp_nondeg :
    (dotProductBilin (ZMod 2) (ZMod 2) :
      BVec ι →ₗ[ZMod 2] BVec ι →ₗ[ZMod 2] ZMod 2).Nondegenerate := by
  constructor
  · intro x hx
    exact dotProduct_eq_zero_iff.mp (fun w => by simpa using hx w)
  · intro y hy
    apply dotProduct_eq_zero_iff.mp
    intro w
    rw [dotProduct_comm]
    simpa using hy w

/-- `(W^⊥)^⊥ = W` for the binary dot product. -/
private lemma perp_perp (W : Submodule (ZMod 2) (BVec ι)) : perp (perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal dp_nondeg dp_refl W

private lemma perp_anti {W W' : Submodule (ZMod 2) (BVec ι)} (h : W ≤ W') : perp W' ≤ perp W :=
  LinearMap.BilinForm.orthogonal_le h

end aux

section prod

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

private lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (v : BVec (σ ⊕ κ)) : v ∈ prodSub A B ↔ seedPart v ∈ A ∧ kernelPart v ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

private lemma prodSub_mono {A : Submodule (ZMod 2) (BVec σ)} {B B' : Submodule (ZMod 2) (BVec κ)}
    (h : B ≤ B') : prodSub A B ≤ prodSub A B' := by
  intro v hv
  rw [mem_prodSub] at hv ⊢
  exact ⟨hv.1, h hv.2⟩

/-- The kernel part of a vector orthogonal to `A ⊕ B` is orthogonal to `B`. -/
private lemma kernelPart_mem_perp (A : Submodule (ZMod 2) (BVec σ))
    (B : Submodule (ZMod 2) (BVec κ)) (v : BVec (σ ⊕ κ)) (hv : v ∈ perp (prodSub A B)) :
    kernelPart v ∈ perp B := by
  rw [perp, LinearMap.BilinForm.mem_orthogonal_iff] at hv ⊢
  intro b hb
  have hmem : joinVec (0 : BVec σ) b ∈ prodSub A B := by
    have hs : seedPart (joinVec (0 : BVec σ) b) = 0 := rfl
    have hk : kernelPart (joinVec (0 : BVec σ) b) = b := rfl
    rw [mem_prodSub, hs, hk]
    exact ⟨A.zero_mem, hb⟩
  have h := hv _ hmem
  simp only [dotProductBilin_apply_apply] at h ⊢
  simpa [dotProduct, Fintype.sum_sum_type, joinVec, kernelPart] using h

/-- Enlarging the Z-stabilizers of a kernel without logical qubits enlarges the set of Z logicals
of `S ⊗ K` and shrinks its set of X logicals. -/
private lemma logicals_mono (S : CSSCode σ) (K K' : CSSCode κ)
    (hK0 : K.IsStabilizerState) (hK'0 : K'.IsStabilizerState) (hsub : K.SZ ≤ K'.SZ) :
    (S.prod K).LZ ⊆ (S.prod K').LZ ∧ (S.prod K').LX ⊆ (S.prod K).LX := by
  have hX : K'.SX ≤ K.SX := by
    rw [hK0, hK'0]
    exact perp_anti hsub
  constructor
  · rintro v ⟨hv1, hv2⟩
    refine ⟨perp_anti (prodSub_mono hX) hv1, ?_⟩
    intro hv3
    apply hv2
    show v ∈ prodSub S.SZ K.SZ
    have hk : kernelPart v ∈ perp K.SX := kernelPart_mem_perp S.SX K.SX v hv1
    rw [hK0, perp_perp] at hk
    have h3 : v ∈ prodSub S.SZ K'.SZ := hv3
    rw [mem_prodSub] at h3 ⊢
    exact ⟨h3.1, hk⟩
  · rintro v ⟨hv1, hv2⟩
    refine ⟨perp_anti (prodSub_mono hsub) hv1, ?_⟩
    intro hv3
    apply hv2
    show v ∈ prodSub S.SX K'.SX
    have hk : kernelPart v ∈ perp K'.SZ := kernelPart_mem_perp S.SZ K'.SZ v hv1
    rw [← hK'0] at hk
    have h3 : v ∈ prodSub S.SX K.SX := hv3
    rw [mem_prodSub] at h3 ⊢
    exact ⟨h3.1, hk⟩

end prod

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (hS : S.IsValid) (K K' : CSSCode κ)
    (hK0 : K.IsStabilizerState) (hK'0 : K'.IsStabilizerState) (hsub : K.SZ ≤ K'.SZ)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (coupledCode S K' M N).dZ ≤ (coupledCode S K M N).dZ ∧
    (coupledCode S K M N).dX ≤ (coupledCode S K' M N).dX ∧
    (coupledCode S K' M N).dZ ≤ (coupledCode S (allPlus κ) M N).dZ := by
  have hKv : K.IsValid := le_of_eq hK0
  have hK'v : K'.IsValid := le_of_eq hK'0
  have hA0 : (allPlus κ).IsStabilizerState := by
    show (⊤ : Submodule (ZMod 2) (BVec κ)) = perp ⊥
    rw [perp, LinearMap.BilinForm.orthogonal_bot]
  have hAv : (allPlus κ).IsValid := le_of_eq hA0
  -- Z distances shrink when the set of Z logicals grows
  have hdZ : ∀ K₁ K₂ : CSSCode κ, K₁.IsValid → K₂.IsValid →
      (S.prod K₁).LZ ⊆ (S.prod K₂).LZ →
      (coupledCode S K₂ M N).dZ ≤ (coupledCode S K₁ M N).dZ := by
    intro K₁ K₂ h₁ h₂ hL
    rw [(eq_11_12 S K₁ hS h₁ M N).2.2.2.2.2.2.1, (eq_11_12 S K₂ hS h₂ M N).2.2.2.2.2.2.1]
    exact biInf_mono fun v hv => hL hv
  refine ⟨hdZ K K' hKv hK'v (logicals_mono S K K' hK0 hK'0 hsub).1, ?_, ?_⟩
  · rw [(eq_11_12 S K hS hKv M N).2.2.2.2.2.1, (eq_11_12 S K' hS hK'v M N).2.2.2.2.2.1]
    exact biInf_mono fun v hv => (logicals_mono S K K' hK0 hK'0 hsub).2 hv
  · exact hdZ (allPlus κ) K' hAv hK'v
      (logicals_mono S (allPlus κ) K' hA0 hK'0 (by intro v hv; simp [allPlus] at hv; simp [hv])).1
