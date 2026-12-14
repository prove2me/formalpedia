-- Prove2me | solution 1 for HardyCausaloid.sufficient_exists
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:52:59.762342+00:00
-- url     : https://prove2.me/submissions/f26e7301-3df5-41ae-82c0-aa1bb75a7522

import Mathlib
import Definitions.hex_41.hex_f8.Def_HardyCausaloid_Fiducial

set_option autoImplicit false

open HardyCausaloid

namespace P2M_cd045681

lemma suff_univ {A S : Type*} (q : A → S → ℝ) [Fintype A] : Sufficient q Finset.univ := by
  classical
  intro α
  refine ⟨Pi.single ⟨α, Finset.mem_univ α⟩ 1, fun s => ?_⟩
  rw [single_one_dotProduct]
  rfl

lemma exists_fiducial {A S : Type*} (q : A → S → ℝ) (Ω : Finset A) (h : Sufficient q Ω) :
    ∃ Ω' ⊆ Ω, Fiducial q Ω' := by
  classical
  obtain ⟨Ω', hmem, hmin⟩ :=
    Finset.exists_min_image (Ω.powerset.filter (Sufficient q)) Finset.card
      ⟨Ω, by simp [h]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hmem
  refine ⟨Ω', hmem.1, hmem.2, fun Ω'' hss hsuf => ?_⟩
  have := hmin Ω''
    (by rw [Finset.mem_filter, Finset.mem_powerset]; exact ⟨hss.subset.trans hmem.1, hsuf⟩)
  exact absurd (Finset.card_lt_card hss) (not_lt.mpr this)

lemma fd_of_suff {A S : Type*} (q : A → S → ℝ) (Ω : Finset A) (h : Sufficient q Ω) :
    FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun s : S => fun α : A => q α s))) := by
  choose r hr using h
  let u : Ω → (A → ℝ) := fun l α => r α l
  have hle : Submodule.span ℝ (Set.range (fun s : S => fun α : A => q α s)) ≤
      Submodule.span ℝ (Set.range u) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun l => q l.1 s, ?_⟩
    funext α
    change _ = q α s
    rw [hr α s]
    simp [u, dotProduct, stateVec, Finset.sum_apply, mul_comm]
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  exact Submodule.finiteDimensional_of_le hle

lemma suff_of_fd {A S : Type*} (q : A → S → ℝ)
    (hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun s : S => fun α : A => q α s)))) :
    ∃ Ω : Finset A, Sufficient q Ω := by
  classical
  set V := Submodule.span ℝ (Set.range (fun s : S => fun α : A => q α s)) with hV
  let e : A → Module.Dual ℝ V := fun α => (LinearMap.proj α : (A → ℝ) →ₗ[ℝ] ℝ).comp V.subtype
  have hfg : (Submodule.span ℝ (Set.range e)).FG := IsNoetherian.noetherian _
  obtain ⟨s', hs'sub, hs'eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  rw [← Set.image_univ] at hs'sub
  obtain ⟨Ω, -, hΩ⟩ := Finset.subset_set_image_iff.mp hs'sub
  refine ⟨Ω, fun α => ?_⟩
  have hmem : e α ∈ Submodule.span ℝ (Set.range (fun l : Ω => e l.1)) := by
    have h1 : e α ∈ Submodule.span ℝ (Set.range e) := Submodule.subset_span ⟨α, rfl⟩
    rw [hs'eq, ← hΩ, Finset.coe_image] at h1
    convert h1 using 2
    ext φ
    simp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  refine ⟨c, fun s => ?_⟩
  have hvs : (fun α : A => q α s) ∈ V := Submodule.subset_span ⟨s, rfl⟩
  have := congrArg (fun φ : Module.Dual ℝ V => φ ⟨_, hvs⟩) hc
  simp [e, dotProduct, stateVec] at this ⊢
  exact this.symm

end P2M_cd045681

open P2M_cd045681

theorem solution {A S : Type*} (q : A → S → ℝ) :
    (FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun s : S => fun α : A => q α s))) ↔
      ∃ Ω : Finset A, Sufficient q Ω) ∧
    (∀ Ω : Finset A, Sufficient q Ω → ∃ Ω' ⊆ Ω, Fiducial q Ω') ∧
    (∀ [Fintype A], Sufficient q Finset.univ) := by
  refine ⟨⟨suff_of_fd q, fun ⟨Ω, hΩ⟩ => fd_of_suff q Ω hΩ⟩, exists_fiducial q, ?_⟩
  intro _
  exact suff_univ q

