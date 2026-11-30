-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.isolation_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:06:34.657049+00:00
-- url     : https://prove2.me/submissions/8986935d-5ba0-4287-84a4-99fbdbc05be3

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RS3_Q_iso
open RecoveryStorage3SUM.Adaptive

lemma part_card {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) :
    (part π i).card = (Finset.univ.filter fun a : A => π a = i).card := by
  unfold part
  rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.attach_eq_univ]

lemma part_card_comp {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (σ : Equiv.Perm A) (i : Fin L) :
    (part (π ∘ σ) i).card = (part π i).card := by
  rw [part_card, part_card]
  apply Finset.card_bij (fun a _ => σ a)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ha ⊢
    exact ha
  · intro a _ b _ h; exact σ.injective h
  · intro b hb
    refine ⟨σ.symm b, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hb ⊢
    exact hb

lemma balanced_comp {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (σ : Equiv.Perm A) :
    IsBalanced (π ∘ σ) ↔ IsBalanced π := by
  unfold IsBalanced
  simp only [part_card_comp]

lemma mem_bs {A : Finset ℤ} {L : ℕ} (π : A → Fin L) : π ∈ balancedSpace A L ↔ IsBalanced π := by
  classical
  unfold balancedSpace
  simp

noncomputable def N (A : Finset ℤ) (L : ℕ) (x y : A) : ℕ :=
  ((balancedSpace A L).filter fun π => π x = π y).card

lemma N_perm (A : Finset ℤ) (L : ℕ) (σ : Equiv.Perm A) (x y : A) :
    N A L (σ x) (σ y) = N A L x y := by
  unfold N
  apply Finset.card_bij (fun π _ => π ∘ σ)
  · intro π hπ
    simp only [Finset.mem_filter, mem_bs] at hπ ⊢
    exact ⟨(balanced_comp π σ).2 hπ.1, hπ.2⟩
  · intro π _ ρ _ h
    funext z
    have := congrFun h (σ.symm z)
    simpa using this
  · intro ρ hρ
    refine ⟨ρ ∘ σ.symm, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_bs] at hρ ⊢
      refine ⟨(balanced_comp (ρ ∘ σ.symm) σ).1 ?_, ?_⟩
      · have : ρ ∘ σ.symm ∘ σ = ρ := by funext z; simp
        rw [Function.comp_assoc, this]; exact hρ.1
      · simpa using hρ.2
    · funext z; simp

lemma N_symm (A : Finset ℤ) (L : ℕ) (x y : A) : N A L x y = N A L y x := by
  unfold N
  congr 1
  apply Finset.filter_congr
  intro π _
  exact eq_comm

lemma N_const (A : Finset ℤ) (L : ℕ) (a a' b b' : A) (h : a ≠ a') (h' : b ≠ b') :
    N A L b b' = N A L a a' := by
  classical
  by_cases hba : b = a'
  · subst hba
    -- N(a,b) = N(b,a) = N(b,b') via swap a b'
    rw [N_symm A L a b]
    by_cases hab' : a = b'
    · subst hab'; rfl
    · have h1 := N_perm A L (Equiv.swap a b') b a
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm h) h', Equiv.swap_apply_left] at h1
      exact h1
  · -- N(a,a') = N(b,a') = N(b,b')
    have h1 := N_perm A L (Equiv.swap a b) a a'
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm hba)] at h1
    have h2 := N_perm A L (Equiv.swap a' b') b a'
    by_cases ha'b' : a' = b'
    · subst ha'b'; rw [← h1]
    · rw [Equiv.swap_apply_of_ne_of_ne hba h', Equiv.swap_apply_left] at h2
      rw [← h1, ← h2]

lemma per_pi (A : Finset ℤ) (L : ℕ) (π : A → Fin L) (hπ : IsBalanced π) :
    ((Finset.univ.offDiag : Finset (A × A)).filter fun p => π p.1 = π p.2).card ≤
      A.card * ((A.card + L - 1) / L - 1) := by
  classical
  have hoff : (Finset.univ.offDiag : Finset (A × A)) =
      (Finset.univ ×ˢ Finset.univ).filter fun p : A × A => p.1 ≠ p.2 := by
    ext p; simp [Finset.mem_offDiag]
  rw [hoff, Finset.filter_filter, Finset.card_filter, Finset.sum_product]
  have hb : ∀ b : A, (∑ b' : A, if b ≠ b' ∧ π b = π b' then 1 else 0) ≤
      (A.card + L - 1) / L - 1 := by
    intro b
    rw [← Finset.card_filter]
    have hsub : (Finset.univ.filter fun b' : A => b ≠ b' ∧ π b = π b') ⊆
        (Finset.univ.filter fun b' : A => π b' = π b).erase b := by
      intro b' hb'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hb' ⊢
      exact ⟨Ne.symm hb'.1, hb'.2.symm⟩
    have hmem : b ∈ (Finset.univ.filter fun b' : A => π b' = π b) := by simp
    calc _ ≤ ((Finset.univ.filter fun b' : A => π b' = π b).erase b).card := Finset.card_le_card hsub
      _ = (Finset.univ.filter fun b' : A => π b' = π b).card - 1 := Finset.card_erase_of_mem hmem
      _ = (part π (π b)).card - 1 := by rw [part_card]
      _ ≤ (A.card + L - 1) / L - 1 := Nat.sub_le_sub_right (hπ (π b)).2 1
  calc (∑ b : A, ∑ b' : A, if b ≠ b' ∧ π b = π b' then 1 else 0)
      ≤ ∑ _b : A, ((A.card + L - 1) / L - 1) := Finset.sum_le_sum fun b _ => hb b
    _ = A.card * ((A.card + L - 1) / L - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

theorem keyN (A : Finset ℤ) (L : ℕ) (a a' : A) (h : a ≠ a') :
    (N A L a a' : ℝ) / ((balancedSpace A L).card : ℝ) ≤ 1 / (L : ℝ) := by
  classical
  set Bs := balancedSpace A L
  set n := A.card
  rcases Nat.eq_zero_or_pos Bs.card with h0 | hpos
  · rw [h0]; simp
  obtain ⟨π0, hπ0⟩ := Finset.card_pos.1 hpos
  have hL : 0 < L := Fin.pos (π0 a)
  have hn2 : 2 ≤ n := by
    have : ({a, a'} : Finset A).card = 2 := Finset.card_pair h
    have h2 : ({a, a'} : Finset A).card ≤ (Finset.univ : Finset A).card := Finset.card_le_univ _
    rw [Finset.card_univ, Fintype.card_coe] at h2
    omega
  set u := (n + L - 1) / L
  -- double counting
  have hsum1 : ∑ p ∈ (Finset.univ.offDiag : Finset (A × A)), N A L p.1 p.2 =
      (n * n - n) * N A L a a' := by
    rw [Finset.sum_congr rfl (fun p hp => N_const A L a a' p.1 p.2 h (Finset.mem_offDiag.1 hp).2.2),
      Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
  have hsum2 : ∑ p ∈ (Finset.univ.offDiag : Finset (A × A)), N A L p.1 p.2 =
      ∑ π ∈ Bs, ((Finset.univ.offDiag : Finset (A × A)).filter fun p => π p.1 = π p.2).card := by
    unfold N
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hsum3 : ∑ π ∈ Bs, ((Finset.univ.offDiag : Finset (A × A)).filter
      fun p => π p.1 = π p.2).card ≤ Bs.card * (n * (u - 1)) := by
    calc _ ≤ ∑ _π ∈ Bs, n * (u - 1) := Finset.sum_le_sum fun π hπ =>
            per_pi A L π ((mem_bs π).1 hπ)
      _ = Bs.card * (n * (u - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hineq : (n * n - n) * N A L a a' ≤ Bs.card * (n * (u - 1)) := by
    rw [← hsum1, hsum2]; exact hsum3
  have huL : u * L ≤ n + L - 1 := Nat.div_mul_le_self _ _
  have hu1 : (u - 1) * L ≤ n - 1 := by
    rw [Nat.sub_one_mul]; omega
  have hnn : n * n - n = n * (n - 1) := by
    rw [Nat.mul_sub_one]
  rw [hnn] at hineq
  have h3 : (n - 1) * N A L a a' ≤ Bs.card * (u - 1) := by
    have : n * ((n - 1) * N A L a a') ≤ n * (Bs.card * (u - 1)) := by
      calc n * ((n - 1) * N A L a a') = n * (n - 1) * N A L a a' := by ring
        _ ≤ Bs.card * (n * (u - 1)) := hineq
        _ = n * (Bs.card * (u - 1)) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have h4 : (n - 1) * (N A L a a' * L) ≤ (n - 1) * Bs.card := by
    calc (n - 1) * (N A L a a' * L) = ((n - 1) * N A L a a') * L := by ring
      _ ≤ (Bs.card * (u - 1)) * L := Nat.mul_le_mul_right _ h3
      _ = Bs.card * ((u - 1) * L) := by ring
      _ ≤ Bs.card * (n - 1) := Nat.mul_le_mul_left _ hu1
      _ = (n - 1) * Bs.card := by ring
  have h5 : N A L a a' * L ≤ Bs.card := Nat.le_of_mul_le_mul_left h4 (by omega)
  have hBs : (0 : ℝ) < Bs.card := by exact_mod_cast hpos
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  rw [div_le_div_iff₀ hBs hLr, one_mul]
  exact_mod_cast h5


theorem main (A : Finset ℤ) (K L : ℕ) (F : Finset A) :
    unifProb (partitionsSpace A K L)
        (fun πs => ∃ a ∈ F, ∀ k : Fin K, ∃ a' ∈ F, a' ≠ a ∧ πs k a' = πs k a) ≤
      (F.card : ℝ) * ((F.card : ℝ) / (L : ℝ)) ^ K := by
  classical
  unfold unifProb partitionsSpace
  set Bs := balancedSpace A L
  set Ω := Fintype.piFinset fun _ : Fin K => Bs
  let bad : A → (A → Fin L) → Prop := fun a π => ∃ a' ∈ F, a' ≠ a ∧ π a' = π a
  suffices key : ((Ω.filter fun πs => ∃ a ∈ F, ∀ k : Fin K, bad a (πs k)).card : ℝ) / Ω.card ≤
      (F.card : ℝ) * ((F.card : ℝ) / (L : ℝ)) ^ K by
    convert key
  have hΩc : Ω.card = Bs.card ^ K := by simp [Ω, Fintype.card_piFinset]
  have hsub : (Ω.filter fun πs => ∃ a ∈ F, ∀ k : Fin K, bad a (πs k)) ⊆
      F.biUnion fun a => Fintype.piFinset fun _ : Fin K => Bs.filter (bad a) := by
    intro πs hπ
    simp only [Finset.mem_filter, Ω, Fintype.mem_piFinset] at hπ
    obtain ⟨hmem, a, ha, hall⟩ := hπ
    rw [Finset.mem_biUnion]
    refine ⟨a, ha, ?_⟩
    rw [Fintype.mem_piFinset]
    intro k
    exact Finset.mem_filter.2 ⟨hmem k, hall k⟩
  have hcoord : ∀ a ∈ F, ((Bs.filter (bad a)).card : ℝ) / Bs.card ≤ (F.card : ℝ) / L := by
    intro a ha
    have hs : Bs.filter (bad a) ⊆ (F.erase a).biUnion fun a' => Bs.filter fun π => π a' = π a := by
      intro π hπ
      simp only [Finset.mem_filter, bad] at hπ
      obtain ⟨hπB, a', ha', hne, heq⟩ := hπ
      rw [Finset.mem_biUnion]
      exact ⟨a', Finset.mem_erase.2 ⟨hne, ha'⟩, Finset.mem_filter.2 ⟨hπB, heq⟩⟩
    have hc : ((Bs.filter (bad a)).card : ℝ) ≤ ∑ a' ∈ F.erase a, (N A L a' a : ℝ) := by
      have := (Finset.card_le_card hs).trans Finset.card_biUnion_le
      unfold N
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos Bs.card with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, div_zero]; positivity
    have hBs : (0 : ℝ) < Bs.card := by exact_mod_cast hpos
    calc ((Bs.filter (bad a)).card : ℝ) / Bs.card ≤ (∑ a' ∈ F.erase a, (N A L a' a : ℝ)) / Bs.card :=
          div_le_div_of_nonneg_right hc hBs.le
      _ = ∑ a' ∈ F.erase a, (N A L a' a : ℝ) / Bs.card := by rw [Finset.sum_div]
      _ ≤ ∑ _a' ∈ F.erase a, 1 / (L : ℝ) := Finset.sum_le_sum fun a' ha' =>
          keyN A L a' a (Finset.mem_erase.1 ha').1
      _ = ((F.erase a).card : ℝ) / L := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (F.card : ℝ) / L := by
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          exact_mod_cast Finset.card_erase_le
  have hcard : ((Ω.filter fun πs => ∃ a ∈ F, ∀ k : Fin K, bad a (πs k)).card : ℝ) ≤
      ∑ a ∈ F, ((Bs.filter (bad a)).card : ℝ) ^ K := by
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [hΩc]
  calc ((Ω.filter fun πs => ∃ a ∈ F, ∀ k : Fin K, bad a (πs k)).card : ℝ) / ((Bs.card ^ K : ℕ) : ℝ)
      ≤ (∑ a ∈ F, ((Bs.filter (bad a)).card : ℝ) ^ K) / ((Bs.card ^ K : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
    _ = ∑ a ∈ F, (((Bs.filter (bad a)).card : ℝ) / Bs.card) ^ K := by
        rw [Finset.sum_div]; push_cast; simp only [div_pow]
    _ ≤ ∑ _a ∈ F, ((F.card : ℝ) / L) ^ K := Finset.sum_le_sum fun a ha =>
        pow_le_pow_left₀ (by positivity) (hcoord a ha) K
    _ = (F.card : ℝ) * ((F.card : ℝ) / (L : ℝ)) ^ K := by rw [Finset.sum_const, nsmul_eq_mul]

end RS3_Q_iso

open RecoveryStorage3SUM.Adaptive in
theorem solution (A : Finset ℤ) (K L : ℕ) (F : Finset A) :
    unifProb (partitionsSpace A K L)
        (fun πs => ∃ a ∈ F, ∀ k : Fin K, ∃ a' ∈ F, a' ≠ a ∧ πs k a' = πs k a) ≤
      (F.card : ℝ) * ((F.card : ℝ) / (L : ℝ)) ^ K := by
  exact RS3_Q_iso.main A K L F
