-- Prove2me | solution 1 for HScattered.Delsarte.proposition_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:50:08.87547+00:00
-- url     : https://prove2.me/submissions/c776cb8b-4871-4165-b434-d7dc3f9b35e5

import Mathlib
import Definitions.hex_12.hex_15.Def_HScattered_Delsarte_DelsarteSetting

open HScattered.Delsarte

namespace P2M_dbc8edd5

variable {F K 𝕍 : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup 𝕍] [Module K 𝕍] [Module F 𝕍] [IsScalarTower F K 𝕍]

lemma mem_orth_iff (D : DelsarteSetting F K 𝕍) (S : Submodule K 𝕍) (v : 𝕍) :
    v ∈ D.orth S ↔ ∀ s ∈ S, D.β v s = 0 := by
  unfold DelsarteSetting.orth
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
  constructor
  · intro h s hs; exact h ⟨s, hs⟩
  · intro h s; exact h s s.2

lemma key [Fintype F] [Fintype K] [FiniteDimensional K 𝕍]
    (D : DelsarteSetting F K 𝕍)
    (hkr : Module.finrank K D.Λ < Module.finrank K 𝕍)
    (hdiamond : ∀ M : Submodule K D.Λ, Module.finrank K M + 1 = Module.finrank K D.Λ →
      Module.finrank F ↥(M.restrictScalars F ⊓ D.U) + 1 < Module.finrank K 𝕍)
    (w : 𝕍) (hwW : w ∈ D.W) (hwo : w ∈ D.orth D.Γ) : w = 0 := by
  by_contra hw0
  have : Finite 𝕍 := Module.finite_of_finite K
  set φ : 𝕍 →ₗ[K] K := D.β.flip w with hφ
  have hφapply : ∀ v, φ v = D.β v w := fun v => rfl
  have hΓ : ∀ s ∈ D.Γ, φ s = 0 := by
    intro s hs
    rw [hφapply]
    exact D.reflexive _ _ ((mem_orth_iff D D.Γ w).1 hwo s hs)
  set φ' : D.Λ →ₗ[K] K := φ.comp D.Λ.subtype with hφ'
  have hφ'ne : φ' ≠ 0 := by
    intro h
    apply hw0
    apply D.nondegenerate
    intro v
    apply D.reflexive
    have hv := Submodule.projection_add_projection_eq_self D.isCompl_Λ_Γ v
    rw [← hφapply, ← hv, map_add]
    have h1 : φ (D.Λ.projection D.Γ D.isCompl_Λ_Γ v) = 0 := by
      have := LinearMap.congr_fun h (D.Λ.projectionOnto D.Γ D.isCompl_Λ_Γ v)
      simpa [hφ'] using this
    have h2 : φ (D.Γ.projection D.Λ D.isCompl_Λ_Γ.symm v) = 0 :=
      hΓ _ (Submodule.projection_apply_mem _ v)
    rw [h1, h2, add_zero]
  -- the hyperplane M
  set M : Submodule K D.Λ := LinearMap.ker φ' with hM
  have hsurj : Function.Surjective φ' := by
    obtain ⟨x, hx⟩ : ∃ x, φ' x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hφ'ne (LinearMap.ext hcon)
    intro c
    refine ⟨(c / φ' x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hx]
  have hMrank : Module.finrank K M + 1 = Module.finrank K D.Λ := by
    have h : Module.finrank K (LinearMap.range φ') + Module.finrank K M =
        Module.finrank K D.Λ := LinearMap.finrank_range_add_finrank_ker φ'
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
    omega
  have hdia := hdiamond M hMrank
  -- the F-linear functional on W
  set ψ : D.W →ₗ[F] K := (φ.restrictScalars F).comp D.W.subtype with hψ
  have hψrange : Module.finrank F (LinearMap.range ψ) ≤ 1 := by
    have hle : LinearMap.range ψ ≤ LinearMap.range (Algebra.linearMap F K) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨c, hc⟩ := D.mem_range_algebraMap x x.2 w hwW
      exact ⟨c, hc⟩
    calc Module.finrank F (LinearMap.range ψ)
        ≤ Module.finrank F (LinearMap.range (Algebra.linearMap F K)) :=
          Submodule.finrank_mono hle
      _ ≤ Module.finrank F F := LinearMap.finrank_range_le _
      _ = 1 := Module.finrank_self F
  have hψker : Module.finrank F (LinearMap.range ψ) + Module.finrank F (LinearMap.ker ψ) =
      Module.finrank K 𝕍 := by
    rw [LinearMap.finrank_range_add_finrank_ker ψ, D.finrank_W]
  -- the projection map
  set pr : 𝕍 →ₗ[K] D.Λ := D.Λ.projectionOnto D.Γ D.isCompl_Λ_Γ with hpr
  set π : LinearMap.ker ψ →ₗ[F] D.Λ :=
    (pr.restrictScalars F).comp (D.W.subtype.comp (LinearMap.ker ψ).subtype) with hπ
  have hπapply : ∀ x : LinearMap.ker ψ, π x = pr ((x : D.W) : 𝕍) := fun x => rfl
  have hπinj : Function.Injective π := by
    intro x y hxy
    rw [hπapply, hπapply] at hxy
    have hsub : pr (((x : D.W) : 𝕍) - ((y : D.W) : 𝕍)) = 0 := by
      rw [map_sub, hxy, sub_self]
    rw [Submodule.projectionOnto_apply_eq_zero_iff] at hsub
    have hW : ((x : D.W) : 𝕍) - ((y : D.W) : 𝕍) ∈ D.W := D.W.sub_mem (x : D.W).2 (y : D.W).2
    have h0 : ((x : D.W) : 𝕍) - ((y : D.W) : 𝕍) ∈ D.W ⊓ D.Γ.restrictScalars F :=
      ⟨hW, hsub⟩
    rw [D.W_inf_Γ, Submodule.mem_bot, sub_eq_zero] at h0
    exact Subtype.ext (Subtype.ext h0)
  have hπrange : LinearMap.range π ≤ M.restrictScalars F ⊓ D.U := by
    rintro _ ⟨x, rfl⟩
    rw [hπapply]
    set v : 𝕍 := ((x : D.W) : 𝕍) with hv
    have hvW : v ∈ D.W := (x : D.W).2
    have hvker : D.β v w = 0 := by
      have := x.2
      rw [LinearMap.mem_ker] at this
      exact this
    have hdecomp := Submodule.projection_add_projection_eq_self D.isCompl_Λ_Γ v
    have hq : D.Γ.projection D.Λ D.isCompl_Λ_Γ.symm v ∈ D.Γ :=
      Submodule.projection_apply_mem _ v
    have hprv : ((pr v : D.Λ) : 𝕍) = v - D.Γ.projection D.Λ D.isCompl_Λ_Γ.symm v := by
      rw [eq_sub_iff_add_eq]
      exact hdecomp
    refine ⟨?_, ?_⟩
    · -- membership in M
      show pr v ∈ M
      rw [hM, LinearMap.mem_ker]
      show φ ((pr v : D.Λ) : 𝕍) = 0
      rw [hprv, map_sub, hφapply, hvker, hΓ _ hq, sub_zero]
    · -- membership in U
      show ((pr v : D.Λ) : 𝕍) ∈ D.W ⊔ D.Γ.restrictScalars F
      rw [hprv, sub_eq_add_neg]
      exact Submodule.add_mem_sup hvW (D.Γ.neg_mem hq)
  have h1 : Module.finrank F (LinearMap.ker ψ) ≤
      Module.finrank F ↥(M.restrictScalars F ⊓ D.U) := by
    rw [← LinearMap.finrank_range_of_inj hπinj]
    exact Submodule.finrank_mono hπrange
  omega

end P2M_dbc8edd5

theorem solution {F K 𝕍 : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup 𝕍] [Module K 𝕍] [Module F 𝕍] [IsScalarTower F K 𝕍]
    [Fintype F] [Fintype K] [FiniteDimensional K 𝕍]
    (D : DelsarteSetting F K 𝕍)
    (hUk : Module.finrank F D.U = Module.finrank K 𝕍)
    (hkr : Module.finrank K D.Λ < Module.finrank K 𝕍)
    (hdiamond : ∀ M : Submodule K D.Λ, Module.finrank K M + 1 = Module.finrank K D.Λ →
      Module.finrank F ↥(M.restrictScalars F ⊓ D.U) + 1 < Module.finrank K 𝕍) :
    Module.finrank F D.dual = Module.finrank K 𝕍 := by
  have : Finite 𝕍 := Module.finite_of_finite K
  set f : 𝕍 →ₗ[F] 𝕍 ⧸ D.orth D.Γ := (D.orth D.Γ).mkQ.restrictScalars F with hf
  have hinj : Function.Injective (f.comp D.W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : Submodule.Quotient.mk (p := D.orth D.Γ) (x : 𝕍) = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero] at hx'
    exact Subtype.ext (P2M_dbc8edd5.key D hkr hdiamond x x.2 hx')
  have hmap : D.dual = LinearMap.range (f.comp D.W.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  rw [hmap, LinearMap.finrank_range_of_inj hinj, D.finrank_W]
