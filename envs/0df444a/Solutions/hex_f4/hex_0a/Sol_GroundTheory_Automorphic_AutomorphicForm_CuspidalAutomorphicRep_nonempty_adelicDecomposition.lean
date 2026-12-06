-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRep.nonempty_adelicDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:55:45.883987+00:00
-- url     : https://prove2.me/submissions/72a5d6a4-6ef8-405a-9525-7c1d1a53c036

import Mathlib
import Definitions.hex_9f.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKMain
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Theorems.hex_9c.hex_c4.Thm_GroundTheory_Automorphic_AdelicGLn_nonempty_tensorDecomposition
import Theorems.hex_23.hex_c0.Thm_GroundTheory_Automorphic_CompactRep_exists_kProj_eq_self
import Theorems.hex_5b.hex_f6.Thm_GroundTheory_Automorphic_CompactRep_isWinProj_kProj
import Theorems.hex_10.hex_09.Thm_GroundTheory_Automorphic_CompactRep_kProj_apply_eq_self_iff
import Theorems.hex_0e.hex_2c.Thm_GroundTheory_Automorphic_CompactRep_kProj_comm
import Theorems.hex_fb.hex_19.Thm_GroundTheory_Automorphic_CompactRep_kProj_kProj
import Theorems.hex_f9.hex_b6.Thm_GroundTheory_Automorphic_CompactRep_kProj_mem
import Theorems.hex_86.hex_4b.Thm_GroundTheory_Automorphic_GKTensor_fixedEnd_apply_of_mem
import Theorems.hex_4d.hex_47.Thm_GroundTheory_Automorphic_GKTensor_fixedEnd_comm
import Theorems.hex_a8.hex_09.Thm_GroundTheory_Automorphic_GKTensor_fixedEnd_mem
import Theorems.hex_fe.hex_bf.Thm_GroundTheory_Automorphic_GKTensor_isSmooth_mGenQuotRep
import Theorems.hex_31.hex_07.Thm_GroundTheory_Automorphic_GKTensor_isSmooth_mGenSubrep
import Theorems.hex_ed.hex_b7.Thm_GroundTheory_Automorphic_GKTensor_isWinProj_fixedEnd
import Theorems.hex_b0.hex_d7.Thm_GroundTheory_Automorphic_GKTensor_range_fixedEnd
import Theorems.hex_57.hex_4f.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_GKModule_rep_comm
import Theorems.hex_fb.hex_85.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_GKModule_subQuot_rep
import Theorems.hex_1c.hex_cb.Thm_GroundTheory_Automorphic_RestrictedTensor_exists_eq_smul_of_commute
import Theorems.hex_a3.hex_1c.Thm_GroundTheory_Automorphic_RestrictedTensor_exists_equiv_outerTensor
import Theorems.hex_73.hex_79.Thm_GroundTheory_Automorphic_RestrictedTensor_mGenQuotMk_injective
import Theorems.hex_9b.hex_aa.Thm_GroundTheory_Automorphic_RestrictedTensor_mGenQuotRep_mk
import Theorems.hex_f0.hex_c0.Thm_GroundTheory_Automorphic_RestrictedTensor_mGenSubrep_le
import Theorems.hex_b4.hex_8d.Thm_GroundTheory_Automorphic_RestrictedTensor_nontrivial_of_irreducible
import Theorems.hex_bc.hex_36.Thm_GroundTheory_Automorphic_RestrictedTensor_outerTensor_tmul
import Theorems.hex_e3.hex_f6.Thm_GroundTheory_Automorphic_RestrictedTensor_tmul_ne_zero_of
import Theorems.hex_ea.hex_82.Thm_GroundTheory_Automorphic_exists_openSubgroup_isCompact_subset
import Theorems.hex_3b.hex_19.Thm_GroundTheory_Automorphic_fixedMap_surjective
import Theorems.hex_46.hex_c5.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_GKModule_apply___mem_6086aaa81b9a
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
universe u
namespace GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module RestrictedTensor CompactRep
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
namespace GKTensor
variable {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G} [CompactSpace K]
namespace GKLModule
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [T2Space L] [TotallyDisconnectedSpace L] {V : Type u} [AddCommGroup V] [Module ℂ V]
  (Mx : GKLModule h K L V)
end GKLModule
end GKTensor
end GroundTheory.Automorphic
end
end
section
noncomputable section
universe u
namespace GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module RestrictedTensor CompactRep
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
namespace GKTensor
variable {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G} [CompactSpace K]
end GKTensor
end GroundTheory.Automorphic
end
end
section
noncomputable section
universe u
namespace GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module RestrictedTensor CompactRep
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
namespace GKTensor
variable {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G} [CompactSpace K]
namespace GKLModule
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [T2Space L] [TotallyDisconnectedSpace L] {V : Type u} [AddCommGroup V] [Module ℂ V]
  (Mx : GKLModule h K L V)
set_option maxHeartbeats 2000000
theorem exists_equiv_outerTensor_gkl (hirr : Mx.IsIrreducible) (hadm : Mx.IsAdmissible) :
    ∃ (H : Subgroup L) (hHc : IsCompact (H : Set L)) (hHo : IsOpen (H : Set L))
      (c : Submodule (MonoidAlgebra ℂ K) Mx.gk.σ.asModule)
      (hc : c ∈ isotypicComponents (MonoidAlgebra ℂ K) Mx.gk.σ.asModule) (N₁ N₂ : Submodule ℂ V),
      N₁ ≤ fixedVectors Mx.τ H ∧ N₂ ≤ fixedVectors Mx.τ H ∧
      N₂ ≤ LinearMap.range (kProj Mx.gk.isKFinite hc) ∧ N₁ ≠ ⊥ ∧ N₂ ≠ ⊥ ∧
      (∀ b, ∀ n ∈ N₂, fixedEnd hadm.1 hHc hHo (Mx.τ b n) ∈ N₂) ∧
      (mGenQuotRep Mx.gk.rep (kProj Mx.gk.isKFinite hc) N₁).IsIrreducible ∧
      (mGenQuotRep Mx.τ (fixedEnd hadm.1 hHc hHo) N₂).IsIrreducible ∧
      ((∀ T : End ℂ ((mGenSubrep Mx.τ N₂).toSubmodule ⧸ mGenKernel Mx.τ (fixedEnd hadm.1 hHc hHo) N₂),
          (∀ b, T * mGenQuotRep Mx.τ (fixedEnd hadm.1 hHc hHo) N₂ b =
            mGenQuotRep Mx.τ (fixedEnd hadm.1 hHc hHo) N₂ b * T) → ∃ c : ℂ, T = c • 1) →
        Nonempty (Mx.fullRep.Equiv
          (outerTensor (mGenQuotRep Mx.gk.rep (kProj Mx.gk.isKFinite hc) N₁)
            (mGenQuotRep Mx.τ (fixedEnd hadm.1 hHc hHo) N₂)))) := by
  classical
  have hτ := hadm.1
  have hσK := Mx.gk.isKFinite
  have hVnt := nontrivial_of_irreducible hirr
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  obtain ⟨H', hH'c, hH'sub⟩ := exists_openSubgroup_isCompact_subset
    ((hτ x₀).mem_nhds (stabilizerOf Mx.τ x₀).one_mem)
  set H : Subgroup L := H'.toSubgroup
  have hHc : IsCompact (H : Set L) := hH'c
  have hHo : IsOpen (H : Set L) := H'.isOpen
  have hx₀H : x₀ ∈ fixedVectors Mx.τ H := fun g hg => hH'sub hg

  have hVHK : ∀ k, ∀ y ∈ fixedVectors Mx.τ H, Mx.gk.σ k y ∈ fixedVectors Mx.τ H := by
    intro k y hy g hg
    rw [← Module.End.mul_apply, ← Mx.comm_σ, Module.End.mul_apply, hy g hg]
  have hVH0 : fixedVectors Mx.τ H ≠ ⊥ := fun hb => hx₀ (by
    have : x₀ ∈ (⊥ : Submodule ℂ V) := hb ▸ hx₀H
    simpa using this)
  obtain ⟨c, hc, y, hyH, hy0, hyc⟩ := exists_kProj_eq_self hσK hVHK hVH0
  set e₁ := kProj hσK hc
  set e₂ := fixedEnd hτ hHc hHo
  have he₁ : IsWinProj Mx.gk.rep e₁ :=
    isWinProj_kProj hσK hc fun Y k y hy => Mx.gk.apply_σ_mem Y k hy
  have he₂ : IsWinProj Mx.τ e₂ := isWinProj_fixedEnd hτ hHc hHo
  have he₁₂ : ∀ g, e₁ * Mx.τ g = Mx.τ g * e₁ := fun g => LinearMap.ext fun v =>
    kProj_comm hσK hc (fun k => (Mx.comm_σ k g).symm) v
  have he₂₁ : ∀ a, e₂ * Mx.gk.rep a = Mx.gk.rep a * e₂ := fun a => LinearMap.ext fun v =>
    fixedEnd_comm hτ hHc hHo (fun g => Mx.rep_comm a g) v
  have hee : e₁ * e₂ = e₂ * e₁ := LinearMap.ext fun v =>
    (kProj_comm hσK hc (T := e₂) (fun k => LinearMap.ext fun w =>
      fixedEnd_comm hτ hHc hHo (fun g => Mx.comm_σ k g) w) v)
  have hW : LinearMap.range (e₁ * e₂) ≤
      LinearMap.range (kProj hσK hc ∘ₗ (fixedVectors Mx.τ H).subtype) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨fixedProj Mx.τ hτ hHc hHo v, rfl⟩
  have hfin : FiniteDimensional ℂ (LinearMap.range (e₁ * e₂)) := by
    have := hadm.2 H hHc hHo c hc
    exact Submodule.finiteDimensional_of_le hW
  have hne : LinearMap.range (e₁ * e₂) ≠ ⊥ := by
    intro hb
    have : y ∈ LinearMap.range (e₁ * e₂) := ⟨y, by
      show e₁ (e₂ y) = y
      rw [fixedEnd_apply_of_mem hτ hHc hHo hyH, hyc]⟩
    rw [hb, Submodule.mem_bot] at this
    exact hy0 this
  obtain ⟨N₁, N₂, hN₁W, hN₂W, hN₁0, hN₂0, -, hN₂st, hπ₁, hπ₂, hequiv⟩ :=
    exists_equiv_outerTensor (hcomm := Mx.rep_comm) hirr he₁ he₂ he₁₂ he₂₁ hee hne
  have hWH : LinearMap.range (e₁ * e₂) ≤ fixedVectors Mx.τ H := by
    rintro _ ⟨v, rfl⟩
    show e₁ (e₂ v) ∈ fixedVectors Mx.τ H
    exact kProj_mem hσK hc hVHK (fixedEnd_mem hτ hHc hHo v)
  have hWc : LinearMap.range (e₁ * e₂) ≤ LinearMap.range (kProj hσK hc) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨e₂ v, rfl⟩
  exact ⟨H, hHc, hHo, c, hc, N₁, N₂, hN₁W.trans hWH, hN₂W.trans hWH, hN₂W.trans hWc, hN₁0, hN₂0,
    hN₂st, hπ₁, hπ₂, hequiv⟩
end GKLModule
end GKTensor
end GroundTheory.Automorphic
end
end
section
noncomputable section
namespace GroundTheory.Automorphic
namespace RestrictedTensor
open Module Set
variable {M : Type*} [Monoid M] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]
section Quotient
variable (ρ : Representation ℂ M V)
variable (e : End ℂ V) (N : Submodule ℂ V)
end Quotient
end RestrictedTensor
end GroundTheory.Automorphic
end
end
section
noncomputable section
universe u
namespace GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module RestrictedTensor CompactRep TensorProduct
open scoped TensorProduct
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} {h : IsExpLieAlgebra G 𝔤} {K : Subgroup G}
  [CompactSpace K]
namespace GKTensor
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [T2Space L] [TotallyDisconnectedSpace L] {V : Type u} [AddCommGroup V] [Module ℂ V]
namespace GKLModule
variable (Mx : GKLModule h K L V)
attribute [local instance] Decomposition.instAddCommGroup₁ Decomposition.instModule₁
  Decomposition.instAddCommGroup₂ Decomposition.instModule₂
set_option maxHeartbeats 4000000
theorem nonempty_decomposition (hirr : Mx.IsIrreducible) (hadm : Mx.IsAdmissible) :
    Nonempty (Mx.Decomposition) := by
  classical
  obtain ⟨H, hHc, hHo, c, hc, N₁, N₂, hN₁H, hN₂H, hN₂c, hN₁0, hN₂0, -, hπ₁, hπ₂, hequiv⟩ :=
    Mx.exists_equiv_outerTensor_gkl hirr hadm
  have hτ := hadm.1
  have hσK := Mx.gk.isKFinite
  set e₁ := kProj hσK hc
  set e₂ := fixedEnd hτ hHc hHo
  set U₁ := mGenSubrep Mx.gk.rep N₁
  set π₁ := Mx.gk.subQuot U₁ (mGenKernel Mx.gk.rep e₁ N₁) (mGenKernel_le_comap Mx.gk.rep e₁ N₁)
  have hπ₁rep : π₁.rep = mGenQuotRep Mx.gk.rep e₁ N₁ := Mx.gk.subQuot_rep _ _ _
  set π₂ := mGenQuotRep Mx.τ e₂ N₂
  set U₂ := mGenSubrep Mx.τ N₂
  have hπ₂s : IsSmooth π₂ := isSmooth_mGenQuotRep hτ e₂ N₂

  have hU₂c : ∀ u ∈ U₂.toSubmodule, kProj hσK hc u = u := by
    let Y : Subrepresentation Mx.τ :=
      ⟨LinearMap.range (kProj hσK hc), fun g v hv => by
        obtain ⟨w, rfl⟩ := hv
        exact ⟨Mx.τ g w, kProj_comm hσK hc (fun k => (Mx.comm_σ k g).symm) w⟩⟩
    intro u hu
    obtain ⟨w, hw⟩ := mGenSubrep_le Mx.τ (X := Y) hN₂c hu
    rw [← hw, kProj_kProj]

  have hπ₂adm : GroundTheory.Automorphic.IsAdmissible π₂ := by
    refine ⟨hπ₂s, fun H' hH'c hH'o => ?_⟩
    have hfin := hadm.2 H' hH'c hH'o c hc
    have hU₂fin : FiniteDimensional ℂ (fixedVectors U₂.toRepresentation H') := by
      let f : fixedVectors U₂.toRepresentation H' →ₗ[ℂ]
          LinearMap.range (kProj hσK hc ∘ₗ (fixedVectors Mx.τ H').subtype) :=
        LinearMap.codRestrict _ (U₂.toSubmodule.subtype ∘ₗ Submodule.subtype _) fun u => by
          have hu : ((u : U₂.toSubmodule) : V) ∈ fixedVectors Mx.τ H' := fun g hg =>
            congrArg Subtype.val (u.2 g hg)
          exact ⟨⟨_, hu⟩, hU₂c _ (u : U₂.toSubmodule).2⟩
      exact Module.Finite.of_injective f fun a b hab => by
        have := congrArg Subtype.val hab
        exact Subtype.ext (Subtype.ext this)
    have hsurj := fixedMap_surjective (isSmooth_mGenSubrep hτ N₂) hπ₂s hH'c hH'o
      (f := mGenQuotMap e₂ N₂) (Submodule.mkQ_surjective _)
    exact Module.Finite.of_surjective _ hsurj

  have he₂ : IsWinProj Mx.τ e₂ := isWinProj_fixedEnd hτ hHc hHo
  have hN₂e : N₂ ≤ LinearMap.range e₂ := fun x hx =>
    ⟨x, fixedEnd_apply_of_mem hτ hHc hHo (hN₂H hx)⟩
  obtain ⟨n₂, hn₂, hn₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN₂0
  set w := mGenQuotMk Mx.τ e₂ N₂ ⟨n₂, hn₂⟩
  have hw0 : w ≠ 0 := by
    intro h0
    have := mGenQuotMk_injective he₂ hN₂e (a₁ := ⟨n₂, hn₂⟩) (a₂ := 0) (by rw [map_zero]; exact h0)
    exact hn₂0 (congrArg Subtype.val this)
  have hwH : w ∈ fixedVectors π₂ H := by
    intro g hg
    show mGenQuotRep Mx.τ e₂ N₂ g (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [mGenQuotRep_mk]
    congr 1
    exact Subtype.ext (hN₂H hn₂ g hg)

  have hschur : ∀ T : End ℂ ((mGenSubrep Mx.τ N₂).toSubmodule ⧸ mGenKernel Mx.τ e₂ N₂),
      (∀ b, T * π₂ b = π₂ b * T) → ∃ c : ℂ, T = c • 1 := by
    intro T hT
    haveI := hπ₂
    have hwin := isWinProj_fixedEnd hπ₂s hHc hHo
    have hfinH : FiniteDimensional ℂ (LinearMap.range (fixedEnd hπ₂s hHc hHo)) := by
      rw [range_fixedEnd]
      exact hπ₂adm.2 H hHc hHo
    have hneH : LinearMap.range (fixedEnd hπ₂s hHc hHo) ≠ ⊥ := by
      rw [range_fixedEnd]
      intro hb
      have : w ∈ (⊥ : Submodule ℂ _) := hb ▸ hwH
      exact hw0 ((Submodule.mem_bot ℂ).1 this)
    exact exists_eq_smul_of_commute hwin hneH hT (LinearMap.ext fun v =>
      (fixedEnd_comm hπ₂s hHc hHo hT v).symm)
  obtain ⟨Φ⟩ := hequiv hschur

  have hπ₁adm : π₁.IsKAdmissible := by
    intro c₁ hc₁

    let j : (U₁.toSubmodule ⧸ mGenKernel Mx.gk.rep e₁ N₁) →ₗ[ℂ] V :=
      Φ.symm.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk ℂ _ _).flip w
    have hj : Function.Injective j := fun a b hab => by
      have := Φ.symm.toLinearEquiv.injective hab
      have h2 : (a - b) ⊗ₜ[ℂ] w = 0 := by
        rw [TensorProduct.sub_tmul]
        exact sub_eq_zero.2 this
      by_contra hne
      exact tmul_ne_zero_of (sub_ne_zero.2 hne) hw0 h2
    have hΦs : ∀ p z, Φ.symm (outerTensor (mGenQuotRep Mx.gk.rep e₁ N₁) π₂ p z) =
        Mx.fullRep p (Φ.symm z) := fun p z =>
      Representation.IntertwiningMap.isIntertwining _ _ Φ.symm.toIntertwiningMap p z
    have hjσ : ∀ k x, j (π₁.σ k x) = Mx.gk.σ k (j x) := fun k x => by
      show Φ.symm (π₁.σ k x ⊗ₜ w) = Mx.gk.σ k (Φ.symm (x ⊗ₜ w))
      have : π₁.σ k x ⊗ₜ[ℂ] w =
          outerTensor (mGenQuotRep Mx.gk.rep e₁ N₁) π₂ (FreeMonoid.of (Sum.inr k), 1) (x ⊗ₜ w) := by
        rw [outerTensor_tmul, map_one, Module.End.one_apply]
        rfl
      rw [this, hΦs]
      show Mx.gk.rep (FreeMonoid.of (Sum.inr k)) (Mx.τ 1 _) = _
      rw [map_one, Module.End.one_apply]
      rfl
    have hjH : ∀ x, j x ∈ fixedVectors Mx.τ H := fun x g hg => by
      show Mx.τ g (Φ.symm (x ⊗ₜ w)) = Φ.symm (x ⊗ₜ w)
      have : x ⊗ₜ[ℂ] w = outerTensor (mGenQuotRep Mx.gk.rep e₁ N₁) π₂ (1, g) (x ⊗ₜ w) := by
        rw [outerTensor_tmul, map_one, Module.End.one_apply, hwH g hg]
      conv_rhs => rw [this, hΦs]
      show _ = Mx.gk.rep 1 (Mx.τ g _)
      rw [map_one, Module.End.one_apply]

    let jK : Representation.IntertwiningMap π₁.σ Mx.gk.σ :=
      ⟨j, fun k => LinearMap.ext fun x => hjσ k x⟩
    let jR := Representation.IntertwiningMap.equivLinearMapAsModule π₁.σ Mx.gk.σ jK
    obtain ⟨S, hS, rfl⟩ := hc₁

    have hjR : Function.Injective jR := hj
    let m := S.map jR
    let eS : S ≃ₗ[MonoidAlgebra ℂ K] m := Submodule.equivMapOfInjective jR hjR S
    have hm : IsSimpleModule (MonoidAlgebra ℂ K) m := by
      rw [isSimpleModule_iff_isAtom] at hS ⊢
      refine ⟨fun hb => hS.1 ?_, fun N hN => ?_⟩
      · apply Submodule.map_injective_of_injective hjR
        rw [Submodule.map_bot]
        exact hb
      · have hle : N.comap jR < S := by
          have h1 : N.comap jR ≤ S := by
            intro x hx
            obtain ⟨y, hy, hyx⟩ := hN.le hx
            rw [← hjR hyx]
            exact hy
          refine lt_of_le_of_ne h1 fun heq => hN.ne ?_
          refine le_antisymm hN.le ?_
          show S.map jR ≤ N
          rw [← heq]
          exact Submodule.map_comap_le _ _
        have := hS.2 _ hle
        refine le_antisymm (fun x hx => ?_) bot_le
        obtain ⟨y, hy, rfl⟩ := hN.le hx
        have hy' : y ∈ N.comap jR := hx
        rw [this, Submodule.mem_bot] at hy'
        rw [hy', map_zero]
        exact Submodule.zero_mem _
    set c' := isotypicComponent (MonoidAlgebra ℂ K) Mx.gk.σ.asModule m
    have hc' : c' ∈ isotypicComponents (MonoidAlgebra ℂ K) Mx.gk.σ.asModule := ⟨m, hm, rfl⟩
    have hle := LinearMap.le_comap_isotypicComponent (S := S) jR
    rw [eS.isotypicComponent_eq (M := Mx.gk.σ.asModule)] at hle
    have hfin := hadm.2 H hHc hHo c' hc'
    let f : LinearMap.range (kProj π₁.isKFinite ⟨S, hS, rfl⟩) →ₗ[ℂ]
        LinearMap.range (kProj hσK hc' ∘ₗ (fixedVectors Mx.τ H).subtype) :=
      LinearMap.codRestrict _ (j ∘ₗ Submodule.subtype _) fun x => by
        have hxself : kProj π₁.isKFinite ⟨S, hS, rfl⟩ x.1 = x.1 := by
          obtain ⟨y, hy⟩ := x.2
          rw [← hy]
          exact kProj_kProj _ _ y
        have hx := (kProj_apply_eq_self_iff π₁.isKFinite ⟨S, hS, rfl⟩).1 hxself
        have h1 : j x ∈ c' := hle hx
        exact ⟨⟨j x, hjH x⟩, (kProj_apply_eq_self_iff hσK hc').2 h1⟩
    exact Module.Finite.of_injective f fun a b hab =>
      Subtype.ext (hj (congrArg Subtype.val hab))
  have hirr₁ : π₁.IsIrreducible := by
    show π₁.rep.IsIrreducible
    rw [hπ₁rep]
    exact hπ₁
  have Φ' : Mx.fullRep.Equiv (outerTensor π₁.rep π₂) := by
    rw [hπ₁rep]
    exact Φ
  exact ⟨{
    W₁ := _
    W₂ := _
    π₁ := π₁
    π₂ := π₂
    isIrreducible₁ := hirr₁
    isKAdmissible₁ := hπ₁adm
    isIrreducible₂ := hπ₂
    isAdmissible₂ := hπ₂adm
    equiv := Φ' }⟩
end GKLModule
end GKTensor
end GroundTheory.Automorphic
end
end
section
noncomputable section
universe u
namespace GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module Filter IsDedekindDomain NumberField GKTensor RestrictedTensor
namespace AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
theorem nonempty_adelicDecomposition {V : Type u} [AddCommGroup V] [Module ℂ V]
    (Mx : AdelicGKModule K n V) (hirr : Mx.IsIrreducible) (hadm : Mx.IsAdmissible) :
    Nonempty (AdelicDecomposition Mx) := by
  obtain ⟨D⟩ := Mx.nonempty_decomposition hirr hadm
  obtain ⟨T⟩ := AdelicGLn.nonempty_tensorDecomposition D.isAdmissible₂ D.isIrreducible₂
  exact ⟨⟨D, T⟩⟩
end AutomorphicForm
end GroundTheory.Automorphic
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module Filter IsDedekindDomain NumberField GKTensor RestrictedTensor
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRep
theorem solution (π : CuspidalAutomorphicRep K n)
    (hadm : π.toModule.IsAdmissible) : Nonempty (AdelicDecomposition π.toModule) := by
  exact AutomorphicForm.nonempty_adelicDecomposition π.toModule π.isIrreducible hadm
