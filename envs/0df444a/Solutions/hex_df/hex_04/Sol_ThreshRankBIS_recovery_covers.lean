-- Prove2me | solution 1 for ThreshRankBIS.recovery_covers
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:33:45.488055+00:00
-- url     : https://prove2.me/submissions/ebb2f333-8a66-4484-bab0-83b2c0360b00

import Mathlib
import Definitions.hex_03.hex_6a.Def_ThreshRankBIS_closure
import Definitions.hex_69.hex_c5.Def_ThreshRankBIS_hardcoreZ
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank
import Definitions.hex_a3.hex_c9.Def_ThreshRankBIS_SatisfiesEq7
import Definitions.hex_04.hex_35.Def_ThreshRankBIS_mWeight
import Definitions.hex_ca.hex_fd.Def_ThreshRankBIS_unionTrial

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Basic

theorem adj_iff {n : ℕ} (E : Fin n → Fin n → Bool) (u v : V n) :
    (HiddenPartition.bip E).Adj u v ↔
      (∃ x y, u = Sum.inl x ∧ v = Sum.inr y ∧ E x y = true) ∨
      (∃ x y, v = Sum.inl x ∧ u = Sum.inr y ∧ E x y = true) := by
  unfold HiddenPartition.bip
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (⟨x, y, h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩)
    · refine ⟨?_, Or.inl ⟨x, y, h1, h2, h3⟩⟩
      subst h1; subst h2; simp
    · refine ⟨?_, Or.inr ⟨x, y, h1, h2, h3⟩⟩
      subst h1; subst h2; simp

theorem isIndep_iff {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) :
    IsIndep E I ↔ ∀ x y, Sum.inl x ∈ I → Sum.inr y ∈ I → E x y = false := by
  unfold IsIndep
  rw [SimpleGraph.isIndepSet_iff]
  constructor
  · intro h x y hx hy
    by_contra hE
    have hE' : E x y = true := by simpa using hE
    have := @h (Sum.inl x) (by simpa using hx) (Sum.inr y) (by simpa using hy) (by simp)
    exact this ((adj_iff E _ _).2 (Or.inl ⟨x, y, rfl, rfl, hE'⟩))
  · intro h u hu v hv _ hadj
    rw [adj_iff] at hadj
    rcases hadj with ⟨x, y, rfl, rfl, hE⟩ | ⟨x, y, rfl, rfl, hE⟩
    · have := h x y (by simpa using hu) (by simpa using hv); simp_all
    · have := h x y (by simpa using hv) (by simpa using hu); simp_all

end ThreshRankBIS.Dev.Basic
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.L4
open ThreshRankBIS ThreshRankBIS.Dev.Basic

/-- assemble a vertex set from its two sides -/
def mk {n : ℕ} (A B : Finset (Fin n)) : Finset (V n) :=
  A.map Function.Embedding.inl ∪ B.map Function.Embedding.inr

theorem card_mk {n : ℕ} (A B : Finset (Fin n)) : #(mk A B) = #A + #B := by
  unfold mk
  rw [card_union_of_disjoint]
  · simp
  · rw [disjoint_left]; intro v hv hv'
    simp only [mem_map] at hv hv'
    obtain ⟨a, _, rfl⟩ := hv
    obtain ⟨b, _, h⟩ := hv'
    simp at h

theorem leftPart_mk {n : ℕ} (A B : Finset (Fin n)) : leftPart (mk A B) = A := by
  ext x; simp [mk, leftPart]

theorem mem_nbhd {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    y ∈ nbhd E A ↔ ∃ x ∈ A, E x y = true := by simp [nbhd]

end ThreshRankBIS.Dev.L4
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Comb
open ThreshRankBIS ThreshRankBIS.Dev.Basic

theorem mem_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    x ∈ closure E A ↔ ∀ y, E x y = true → y ∈ nbhd E A := by
  simp only [closure, nbhd, mem_filter, mem_univ, true_and, mem_singleton, exists_eq_left,
    subset_iff]

theorem subset_closure {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    A ⊆ closure E A := by
  intro x hx
  rw [mem_closure]
  intro y hy
  rw [L4.mem_nbhd]; exact ⟨x, hx, hy⟩

theorem mem_mk_inl {n : ℕ} (A B : Finset (Fin n)) (x : Fin n) : (Sum.inl x : V n) ∈ L4.mk A B ↔ x ∈ A := by
  simp [L4.mk]

theorem mem_mk_inr {n : ℕ} (A B : Finset (Fin n)) (y : Fin n) : (Sum.inr y : V n) ∈ L4.mk A B ↔ y ∈ B := by
  simp [L4.mk]

theorem MA_eq_mk {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    MA E A = L4.mk (closure E A) (univ \ nbhd E A) := rfl

theorem mem_MA_inl {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (x : Fin n) :
    (Sum.inl x : V n) ∈ MA E A ↔ x ∈ closure E A := by rw [MA_eq_mk, mem_mk_inl]

theorem mem_MA_inr {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (y : Fin n) :
    (Sum.inr y : V n) ∈ MA E A ↔ y ∉ nbhd E A := by rw [MA_eq_mk, mem_mk_inr]; simp

theorem MA_indep {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) : IsIndep E (MA E A) := by
  rw [isIndep_iff]
  intro x y hx hy
  rw [mem_MA_inl, mem_closure] at hx
  rw [mem_MA_inr] at hy
  by_contra h
  exact hy (hx y (by simpa using h))

theorem card_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    (#(MA E A) : ℤ) = (n : ℤ) - deficit E A := by
  rw [MA_eq_mk, L4.card_mk, card_sdiff_of_subset (subset_univ _)]
  have : #(nbhd E A) ≤ n := by simpa using card_le_univ (nbhd E A)
  unfold deficit
  simp only [card_univ, Fintype.card_fin]
  push_cast [Nat.cast_sub this]; ring

theorem indep_subset_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) (J : Finset (V n))
    (hJ : IsIndep E J) (hA : leftPart J = A) : J ⊆ MA E A := by
  have h := (isIndep_iff E J).1 hJ
  intro v hv
  rcases v with x | y
  · have : x ∈ A := by rw [← hA]; simp [leftPart, hv]
    rw [mem_MA_inl]; exact subset_closure E A this
  · rw [mem_MA_inr, L4.mem_nbhd]
    rintro ⟨x, hx, hE⟩
    have hxJ : Sum.inl x ∈ J := by
      have : x ∈ leftPart J := by rw [hA]; exact hx
      simpa [leftPart] using this
    have := h x y hxJ hv; simp_all

theorem indep_mono {n : ℕ} (E : Fin n → Fin n → Bool) {I J : Finset (V n)} (h : J ⊆ I)
    (hI : IsIndep E I) : IsIndep E J := by
  rw [isIndep_iff] at *
  intro x y hx hy; exact hI x y (h hx) (h hy)

theorem leftPart_MA {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    leftPart (MA E A) = closure E A := by
  rw [MA_eq_mk, L4.leftPart_mk]

theorem max_eq_MA {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) (hI : IsMaxIndep E I) :
    MA E (leftPart I) = I := by
  have hsub : I ⊆ MA E (leftPart I) := indep_subset_MA E _ I hI.1 rfl
  by_contra hne
  have hss : I ⊂ MA E (leftPart I) := lt_of_le_of_ne hsub (Ne.symm hne)
  obtain ⟨v, hvM, hvI⟩ := Finset.exists_of_ssubset hss
  apply hI.2 v hvI
  exact indep_mono E (insert_subset hvM hsub) (MA_indep E _)

theorem closed_of_max {n : ℕ} (E : Fin n → Fin n → Bool) (I : Finset (V n)) (hI : IsMaxIndep E I) :
    IsClosedLeft E (leftPart I) := by
  unfold IsClosedLeft
  have := congrArg leftPart (max_eq_MA E I hI)
  rw [leftPart_MA] at this
  exact this

/-- `S_A △ Y`-type identity: `M_A △ Y = S_A`. -/
theorem MA_symmDiff_Ys {n : ℕ} (E : Fin n → Fin n → Bool) (A : Finset (Fin n)) :
    symmDiff (MA E A) (Ys n) = SA E A := by
  ext v
  rcases v with x | y
  · simp [symmDiff_def, mem_MA_inl, Ys, SA]
  · simp [symmDiff_def, mem_MA_inr, Ys, SA]

end ThreshRankBIS.Dev.Comb
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS.Dev.Rec
open ThreshRankBIS ThreshRankBIS.Dev.Basic ThreshRankBIS.Dev.Comb

theorem recovery_covers {n : ℕ} (E : Fin n → Fin n → Bool)
    (ρ : ℝ) (𝒞 : Finset (Finset (V n)))
    (h7 : SatisfiesEq7 ρ E 𝒞) (T : ℕ) (hT : 1 ≤ T) :
    ∀ I : Finset (V n), IsMaxIndep E I → (n : ℤ) - T + 1 ≤ #I →
      ∃ C ∈ 𝒞, (n : ℤ) - ((T - 1 : ℕ) : ℤ) ≤ #I ∧
        #(symmDiff I (symmDiff C (Ys n))) ≤ kappa ρ * T := by
  intro I hI hcard
  have hMA := max_eq_MA E I hI
  have hcl := closed_of_max E I hI
  set A := leftPart I with hAdef
  have hdef : deficit E A = (n : ℤ) - #I := by
    have := card_MA E A; rw [hMA] at this; linarith
  have hT' : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
  obtain ⟨C, hC, hCle⟩ := h7 A hcl
  refine ⟨C, hC, by omega, ?_⟩
  have heq : symmDiff I (symmDiff C (Ys n)) = symmDiff (SA E A) C := by
    rw [← MA_symmDiff_Ys E A, hMA, symmDiff_comm C (Ys n), ← symmDiff_assoc]
  rw [heq]
  have hd : deficit E A + 1 ≤ T := by omega
  have hd' : (deficit E A : ℝ) + 1 ≤ T := by exact_mod_cast hd
  have hk : (0 : ℝ) ≤ kappa ρ := by positivity
  have : (#(symmDiff (SA E A) C) : ℝ) ≤ (kappa ρ : ℝ) * T :=
    hCle.trans (mul_le_mul_of_nonneg_left hd' hk)
  exact_mod_cast this

end ThreshRankBIS.Dev.Rec
end

section
set_option autoImplicit false
open Finset

namespace ThreshRankBIS

theorem chk_recovery_covers {n d : ℕ} (E : Fin n → Fin n → Bool) (hreg : IsRegular E d)
    (hd : 1 ≤ d) (hn : 0 < n) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (𝒞 : Finset (Finset (V n)))
    (h7 : SatisfiesEq7 ρ E 𝒞) (T : ℕ) (hT : 1 ≤ T) :
    ∀ I : Finset (V n), IsMaxIndep E I → (n : ℤ) - T + 1 ≤ #I →
      ∃ C ∈ 𝒞, (n : ℤ) - ((T - 1 : ℕ) : ℤ) ≤ #I ∧
        #(symmDiff I (symmDiff C (Ys n))) ≤ kappa ρ * T :=
  Dev.Rec.recovery_covers E ρ 𝒞 h7 T hT

end ThreshRankBIS
end

theorem solution : type_of% @ThreshRankBIS.chk_recovery_covers := @ThreshRankBIS.chk_recovery_covers
