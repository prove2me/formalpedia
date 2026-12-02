-- Prove2me | solution 1 for GMRDiversity.lemma_2_step_i_extend
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:03:47.943626+00:00
-- url     : https://prove2.me/submissions/6be08a7b-e857-487f-ae12-f3b98934b75e

import Mathlib
import Definitions.hex_8e.hex_be.Def_ExtremalForrelation_Nonadaptive_Basic
import Definitions.hex_75.hex_8b.Def_GMRDiversity_Nondeg
import Theorems.hex_08.hex_2e.Thm_GMRDiversity_lemma_2_step_i_decomp

section
namespace GMRDiversity.Dev.Alg
open ExtremalForrelation.Nonadaptive

theorem dot_add_left {n : ℕ} (x y z : V n) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_add_right {n : ℕ} (x y z : V n) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem dot_comm {n : ℕ} (x y : V n) : dot x y = dot y x := by
  simp [dot, mul_comm]

theorem dot_smul_left {n : ℕ} (c : ZMod 2) (x y : V n) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

theorem dot_smul_right {n : ℕ} (c : ZMod 2) (x y : V n) : dot x (c • y) = c * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem card_ker_half {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    (f : M →ₗ[ZMod 2] ZMod 2) (hf : ∃ m, f m ≠ 0) :
    2 * Nat.card (LinearMap.ker f) = Nat.card M := by
  have hsurj : Function.Surjective f := by
    obtain ⟨m, hm⟩ := hf
    intro c
    have h1 : f m = 1 := by
      revert hm; generalize f m = t; revert t; decide
    refine ⟨c • m, ?_⟩
    simp [h1]
  have e := (f.quotKerEquivOfSurjective hsurj).toEquiv
  have h2 : Nat.card (M ⧸ LinearMap.ker f) = 2 := by
    rw [Nat.card_congr e]; simp
  have := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  rw [h2] at this
  omega

theorem inf_span_single_eq_bot {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (P : Submodule (ZMod 2) M) (v : M) (hv : v ∉ P) : P ⊓ Submodule.span (ZMod 2) {v} = ⊥ := by
  rw [eq_bot_iff]
  rintro y ⟨hyP, hy⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have : c = 0 ∨ c = 1 := by
    clear hyP hy hv
    revert c; decide
  rcases this with rfl | rfl
  · simp
  · exact absurd (by simpa using hyP) hv

theorem finrank_sup_single {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    (P : Submodule (ZMod 2) M) (v : M) (hv : v ∉ P) :
    Module.finrank (ZMod 2) ↥(P ⊔ Submodule.span (ZMod 2) {v}) = Module.finrank (ZMod 2) P + 1 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq P (Submodule.span (ZMod 2) {v})
  rw [inf_span_single_eq_bot P v hv, finrank_bot] at h
  have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ P.zero_mem)
  rw [finrank_span_singleton hv0] at h
  omega

theorem card_one_half {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] [Finite M]
    (f : M →ₗ[ZMod 2] ZMod 2) (hf : ∃ m, f m ≠ 0) :
    2 * Nat.card {m : M // f m = 1} = Nat.card M := by
  have h1 := card_ker_half f hf
  have e1 : Nat.card (LinearMap.ker f) = Nat.card {m : M // f m = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun m => by simp))
  have e2 : Nat.card {m : M // ¬ f m = 0} = Nat.card {m : M // f m = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun m => by
      generalize f m = t; revert t; decide))
  have e3 := Nat.card_congr (Equiv.sumCompl (fun m : M => f m = 0))
  rw [Nat.card_sum] at e3
  omega

end GMRDiversity.Dev.Alg
end

section
namespace GMRDiversity
open ExtremalForrelation.Nonadaptive GMRDiversity.Dev.Alg

namespace Dev.Ie

theorem mem_orth_comm {n : ℕ} {S : Submodule (ZMod 2) (V n)} {s h : V n} (hs : s ∈ S)
    (hh : h ∈ orth S) : dot h s = 0 := by rw [dot_comm]; exact hh s hs

/-- y = s' + c • h with h in orth S -/
theorem nondeg_single {n : ℕ} (S : Submodule (ZMod 2) (V n)) (hS : Nondeg S) (h : V n)
    (hh : h ∈ orth S) (h1 : dot h h = 1) :
    Nondeg (S ⊔ Submodule.span (ZMod 2) {h}) := by
  unfold Nondeg
  rw [eq_bot_iff]
  rintro y ⟨hyT, hyo⟩
  obtain ⟨s', hs', z, hz, rfl⟩ := Submodule.mem_sup.mp hyT
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hhT : h ∈ S ⊔ Submodule.span (ZMod 2) {h} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self h)
  have h0 := hyo h hhT
  rw [dot_add_right, dot_smul_right, h1, mem_orth_comm hs' hh] at h0
  have hc : c = 0 := by simpa using h0
  subst hc
  simp only [zero_smul, add_zero] at hyo hyT ⊢
  have hS' : s' ∈ orth S := fun x hx => hyo x (Submodule.mem_sup_left hx)
  have : s' ∈ S ⊓ orth S := ⟨hs', hS'⟩
  rw [hS] at this
  exact this

theorem nondeg_pair {n : ℕ} (S : Submodule (ZMod 2) (V n)) (hS : Nondeg S) (h1 h2 : V n)
    (hh1 : h1 ∈ orth S) (hh2 : h2 ∈ orth S) (d11 : dot h1 h1 = 0) (d22 : dot h2 h2 = 0)
    (d12 : dot h1 h2 = 1) :
    Nondeg ((S ⊔ Submodule.span (ZMod 2) {h1}) ⊔ Submodule.span (ZMod 2) {h2}) := by
  unfold Nondeg
  rw [eq_bot_iff]
  rintro y ⟨hyT, hyo⟩
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hyT
  obtain ⟨c2, rfl⟩ := Submodule.mem_span_singleton.mp hz
  obtain ⟨s', hs', z1, hz1, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c1, rfl⟩ := Submodule.mem_span_singleton.mp hz1
  have h1T : h1 ∈ (S ⊔ Submodule.span (ZMod 2) {h1}) ⊔ Submodule.span (ZMod 2) {h2} :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h1))
  have h2T : h2 ∈ (S ⊔ Submodule.span (ZMod 2) {h1}) ⊔ Submodule.span (ZMod 2) {h2} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self h2)
  have e1 := hyo h1 h1T
  have e2 := hyo h2 h2T
  simp only [dot_add_right, dot_smul_right, d11, d22, d12, mem_orth_comm hs' hh1,
    mem_orth_comm hs' hh2, dot_comm h2 h1] at e1 e2
  have hc2 : c2 = 0 := by simpa using e1
  have hc1 : c1 = 0 := by simpa using e2
  subst hc1; subst hc2
  simp only [zero_smul, add_zero] at hyo ⊢
  have hS' : s' ∈ orth S := fun x hx =>
    hyo x (Submodule.mem_sup_left (Submodule.mem_sup_left hx))
  have : s' ∈ S ⊓ orth S := ⟨hs', hS'⟩
  rw [hS] at this
  exact this

theorem sup_span_eq {n : ℕ} (S : Submodule (ZMod 2) (V n)) (s h a : V n) (hs : s ∈ S)
    (ha : a = s + h) :
    S ⊔ Submodule.span (ZMod 2) {a} = S ⊔ Submodule.span (ZMod 2) {h} := by
  apply le_antisymm
  · apply sup_le le_sup_left
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx; subst ha
    exact Submodule.add_mem _ (Submodule.mem_sup_left hs)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h))
  · apply sup_le le_sup_left
    rw [Submodule.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have : x = a - s := by rw [ha]; abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self a))
      (Submodule.mem_sup_left hs)

theorem sup_span_pair_eq {n : ℕ} (S : Submodule (ZMod 2) (V n)) (s₁ s₂ h₁ h₂ a₁ a₂ : V n)
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (ha₁ : a₁ = s₁ + h₁) (ha₂ : a₂ = s₂ + h₂) :
    S ⊔ Submodule.span (ZMod 2) {a₁, a₂} =
      (S ⊔ Submodule.span (ZMod 2) {h₁}) ⊔ Submodule.span (ZMod 2) {h₂} := by
  apply le_antisymm
  · apply sup_le (le_trans le_sup_left le_sup_left)
    rw [Submodule.span_le]
    intro x hx
    rcases hx with rfl | hx
    · subst ha₁
      exact Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left hs₁)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h₁)))
    · rw [Set.mem_singleton_iff] at hx
      subst hx; subst ha₂
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.mem_sup_left hs₂))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self h₂))
  · apply sup_le
    · apply sup_le le_sup_left
      rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have : x = a₁ - s₁ := by rw [ha₁]; abel
      rw [this]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        (Submodule.mem_sup_left hs₁)
    · rw [Submodule.span_le]
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have : x = a₂ - s₂ := by rw [ha₂]; abel
      rw [this]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        (Submodule.mem_sup_left hs₂)

/-- the squaring functional on a subspace -/
def sqL {n : ℕ} (H : Submodule (ZMod 2) (V n)) : H →ₗ[ZMod 2] ZMod 2 where
  toFun h := dot (h : V n) h
  map_add' a b := by
    simp only [Submodule.coe_add, dot_add_left, dot_add_right, dot_comm (b : V n) a]
    exact (by
      generalize dot (a : V n) a = p; generalize dot (a : V n) b = q
      generalize dot (b : V n) b = r; revert p q r; decide)
  map_smul' c a := by
    simp only [Submodule.coe_smul, dot_smul_left, dot_smul_right, RingHom.id_apply, smul_eq_mul]
    generalize dot (a : V n) a = p; revert c p; decide

def pairL {n : ℕ} (H : Submodule (ZMod 2) (V n)) (h₁ : V n) : H →ₗ[ZMod 2] ZMod 2 where
  toFun h := dot h₁ (h : V n)
  map_add' a b := by simp [dot_add_right]
  map_smul' c a := by simp [dot_smul_right]

theorem card_sub {n : ℕ} (H : Submodule (ZMod 2) (V n)) (q : V n → Prop) (f : H →ₗ[ZMod 2] ZMod 2)
    (hf : ∃ m, f m ≠ 0) (hq : ∀ m : H, q m ↔ f m = 1) :
    2 * Nat.card {h : V n // h ∈ H ∧ q h} = Nat.card H := by
  rw [← card_one_half f hf]
  congr 1
  apply Nat.card_congr
  exact
    { toFun := fun h => ⟨⟨h.1, h.2.1⟩, (hq _).1 h.2.2⟩
      invFun := fun m => ⟨m.1.1, m.1.2, (hq _).2 m.2⟩
      left_inv := fun h => rfl
      right_inv := fun m => rfl }

end Dev.Ie

open Dev.Ie in
theorem chk_lemma_2_step_i_extend {n : ℕ} (S : Submodule (ZMod 2) (V n)) (hS : Nondeg S) :
    (∀ s h a : V n, s ∈ S → h ∈ orth S → dot h h = 1 → a = s + h →
      Nondeg (S ⊔ Submodule.span (ZMod 2) {a}) ∧
      Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {a}) =
        Module.finrank (ZMod 2) S + 1) ∧
    ((∀ h ∈ orth S, dot h h = 0) →
      ∀ s₁ s₂ h₁ h₂ a₁ a₂ : V n, s₁ ∈ S → s₂ ∈ S → h₁ ∈ orth S → h₂ ∈ orth S →
        dot h₁ h₂ = 1 → a₁ = s₁ + h₁ → a₂ = s₂ + h₂ →
        Nondeg (S ⊔ Submodule.span (ZMod 2) {a₁, a₂}) ∧
        Module.finrank (ZMod 2) ↥(S ⊔ Submodule.span (ZMod 2) {a₁, a₂}) =
          Module.finrank (ZMod 2) S + 2) ∧
    ((∃ h ∈ orth S, dot h h ≠ 0) →
      2 * Nat.card {h : V n // h ∈ orth S ∧ dot h h = 1} = Nat.card (orth S)) ∧
    (∀ h₁ ∈ orth S, h₁ ≠ 0 →
      2 * Nat.card {h : V n // h ∈ orth S ∧ dot h₁ h = 1} = Nat.card (orth S)) := by
  have hnot : ∀ y : V n, y ∈ S → y ∈ orth S → y = 0 := by
    intro y h1 h2
    have : y ∈ S ⊓ orth S := ⟨h1, h2⟩
    rw [hS] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h a hs hh h1 ha
    rw [sup_span_eq S s h a hs ha]
    refine ⟨nondeg_single S hS h hh h1, ?_⟩
    apply finrank_sup_single
    intro hmem
    have := hnot h hmem hh
    rw [this] at h1
    simp [dot] at h1
  · intro hsq s₁ s₂ h₁ h₂ a₁ a₂ hs₁ hs₂ hh₁ hh₂ d12 ha₁ ha₂
    rw [sup_span_pair_eq S s₁ s₂ h₁ h₂ a₁ a₂ hs₁ hs₂ ha₁ ha₂]
    refine ⟨nondeg_pair S hS h₁ h₂ hh₁ hh₂ (hsq _ hh₁) (hsq _ hh₂) d12, ?_⟩
    have n1 : h₁ ∉ S := by
      intro hmem
      have := hnot h₁ hmem hh₁
      rw [this] at d12
      simp [dot] at d12
    have n2 : h₂ ∉ S ⊔ Submodule.span (ZMod 2) {h₁} := by
      intro hmem
      obtain ⟨s', hs', z, hz, hz2⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have : dot h₁ h₂ = 0 := by
        rw [← hz2, dot_add_right, dot_smul_right, hsq _ hh₁, mem_orth_comm hs' hh₁]
        simp
      rw [this] at d12
      exact absurd d12 (by decide)
    rw [finrank_sup_single _ _ n2, finrank_sup_single _ _ n1]
  · rintro ⟨h0, hh0, hne⟩
    apply card_sub (orth S) _ (sqL (orth S)) ⟨⟨h0, hh0⟩, hne⟩
    intro m
    rfl
  · intro h₁ hh₁ hne
    have hex : ∃ m : orth S, pairL (orth S) h₁ m ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hne
      have hmem : h₁ ∈ orth (orth S) := by
        intro x hx
        rw [dot_comm]
        exact hc ⟨x, hx⟩
      have hh := (lemma_2_step_i_decomp S hS).2.1
      rw [hh] at hmem
      exact hnot h₁ hmem hh₁
    apply card_sub (orth S) _ (pairL (orth S) h₁) hex
    intro m
    rfl

end GMRDiversity
end

theorem solution : type_of% @GMRDiversity.chk_lemma_2_step_i_extend := @GMRDiversity.chk_lemma_2_step_i_extend
