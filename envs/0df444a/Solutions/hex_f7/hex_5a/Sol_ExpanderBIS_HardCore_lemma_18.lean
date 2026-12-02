-- Prove2me | solution 1 for ExpanderBIS.HardCore.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T08:23:46.913947+00:00
-- url     : https://prove2.me/submissions/d8956015-fff8-44d6-9143-9cf7ef26c8a8

import Mathlib
import Definitions.hex_7b.hex_c2.Def_ExpanderBIS_HardCore_Setting

open ExpanderBIS ExpanderBIS.HardCore
open Finset

-- ============================================================
-- lemma_18 outline.  Target: an independent set I in a bipartite
-- alpha-expander cannot be "large" (more than half the side) on
-- BOTH sides at once:
--   2 * #(I ∩ O) ≤ #O ∨ 2 * #(I \ O) ≤ #(univ \ O).
--
-- Proof by contradiction: assume 2*#S > #O and 2*#T > #E with
-- S := I ∩ O, T := I \ O.  Let a0 := #O/2, b0 := #E/2 (nat).
--  (L_subS / L_subT)  pick S' ⊆ S with #S' = a0, T' ⊆ T with #T' = b0.
--  (L_bnd_S / L_bnd_T) ∂S' ⊆ E \ T and ∂T' ⊆ O \ S  (no cross-edges).
--  (L_Qle / L_Rle)    #(E \ T) ≤ b0 and #(O \ S) ≤ a0.
--  Expansion on S' (O-side) and T' (E-side) then give
--     (1+α)*a0 ≤ #(∂S') ≤ #(E\T) ≤ b0     and     (1+α)*b0 ≤ #(∂T') ≤ #(O\S) ≤ a0.
--  If a0>0 and b0>0 these multiply to (1+α)^2 ≤ 1, impossible  (L_product).
--  Otherwise one of a0, b0 is 0, forcing both to be 0 (L_small), so
--  #O, #E ≤ 1 and hence #V = #O + #E ≤ 2, contradicting #V ≥ 3 (L_card_sum).
-- ============================================================

namespace P2MHole01_d0bf29fa
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj] (O : Finset V) (hbip : IsBipartiteWrt G O) (I : Finset V) (hI : IsIndep G I)
  (A : Finset V) (hA : A ⊆ I ∩ O) : vertexBoundary G A ⊆ (univ \ O) \ (I \ O) := by
  intro v hv
  have hvb : v ∈ (univ \ A).filter (fun w => ∃ u ∈ A, G.Adj u w) := by
    simpa [vertexBoundary] using hv
  obtain ⟨_, ⟨u, huA, huv⟩⟩ := Finset.mem_filter.mp hvb
  obtain ⟨huI, huO⟩ := Finset.mem_inter.mp (hA huA)
  have hvO : v ∉ O := (hbip u v huv).mp huO
  have hvI : v ∉ I := fun hvI' => (hI u huI v hvI') huv
  exact Finset.mem_sdiff.2
    ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvO⟩,
     fun hvIO => hvI (Finset.mem_sdiff.mp hvIO).1⟩
end P2MHole01_d0bf29fa

-- (L_bnd_S) -- riskiest : the geometric heart.  Any `A` in the odd part `S`
-- has its whole vertex boundary on the even side and outside `T`, because an
-- edge from `A` into `T` would join two vertices of the independent set `I`.
lemma L_bnd_S {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V)
    (hbip : IsBipartiteWrt G O) (I : Finset V) (hI : IsIndep G I)
    (A : Finset V) (hA : A ⊆ I ∩ O) :
    vertexBoundary G A ⊆ (univ \ O) \ (I \ O) := by
  (first | exact P2MHole01_d0bf29fa.solution G O hbip I hI A hA | (apply P2MHole01_d0bf29fa.solution <;> assumption))

namespace P2MHole02_f93856f7
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (G : SimpleGraph V)
  [inst_2 : DecidableRel G.Adj] (O : Finset V) (hbip : IsBipartiteWrt G O) (I : Finset V) (hI : IsIndep G I)
  (B : Finset V) (hB : B ⊆ I \ O) : vertexBoundary G B ⊆ O \ (I ∩ O) := by
  intro v hv
  letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
  dsimp only [vertexBoundary] at hv
  have hmem := Finset.mem_filter.mp hv
  obtain ⟨u, hu, huv⟩ := hmem.2
  have hIu : u ∈ I := (Finset.mem_sdiff.mp (hB hu)).1
  have hOuc : u ∉ O := (Finset.mem_sdiff.mp (hB hu)).2
  have hnotI : v ∉ I := by
    by_contra hvI
    exact hI u hIu v hvI huv
  have hO : v ∈ O := by
    by_contra hnO
    exact hOuc ((hbip u v huv).mpr hnO)
  have hnotIO : v ∉ I ∩ O := by
    by_contra hvIO
    exact hnotI (Finset.mem_inter.mp hvIO).1
  exact Finset.mem_sdiff.mpr ⟨hO, hnotIO⟩
end P2MHole02_f93856f7

-- (L_bnd_T) symmetric: any `B` in the even part `T` has its boundary in `O \ S`.
lemma L_bnd_T {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (O : Finset V)
    (hbip : IsBipartiteWrt G O) (I : Finset V) (hI : IsIndep G I)
    (B : Finset V) (hB : B ⊆ I \ O) :
    vertexBoundary G B ⊆ O \ (I ∩ O) := by
  (first | exact P2MHole02_f93856f7.solution G O hbip I hI B hB | (apply P2MHole02_f93856f7.solution <;> assumption))

namespace P2MHole03_7ea300c6
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (O I : Finset V)
  (hS : (2 : ℕ) * #(I ∩ O) > #O) : ∃ S' ⊆ I ∩ O, #S' = #O / (2 : ℕ) ∧ (2 : ℕ) * #S' ≤ #O := by
  have hdiv : #O / 2 ≤ #(I ∩ O) := by
    rw [Nat.div_le_iff_le_mul (by norm_num : 0 < 2)]
    calc
      #O ≤ (2 : ℕ) * #(I ∩ O) := Nat.le_of_lt hS
      _ ≤ #(I ∩ O) * 2 + 1 := by omega
  obtain ⟨S', hsub, hcard⟩ := Finset.exists_subset_card_eq hdiv
  refine ⟨S', hsub, hcard, ?_⟩
  rw [hcard, mul_comm]
  exact Nat.div_mul_le_self #O 2
end P2MHole03_7ea300c6

-- (L_subS) a half-size subset S' of the (large) odd part S.
lemma L_subS {V : Type*} [Fintype V] [DecidableEq V]
    (O : Finset V) (I : Finset V) (hS : 2 * #(I ∩ O) > #O) :
    ∃ S' : Finset V, S' ⊆ I ∩ O ∧ #S' = #O / 2 ∧ 2 * #S' ≤ #O := by
  (first | exact P2MHole03_7ea300c6.solution O I hS | (apply P2MHole03_7ea300c6.solution <;> assumption))

namespace P2MHole04_5511da61
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (O I : Finset V)
  (hT : (2 : ℕ) * #(I \ O) > #(univ \ O)) :
  ∃ T' ⊆ I \ O, #T' = #(univ \ O) / (2 : ℕ) ∧ (2 : ℕ) * #T' ≤ #(univ \ O) := by
  have h_small : #(univ \ O) / 2 ≤ #(I \ O) := by
    omega
  obtain ⟨T', hsub, hcard⟩ := Finset.le_card_iff_exists_subset_card.mp h_small
  refine ⟨T', hsub, hcard, ?_⟩
  rw [hcard]
  exact Nat.mul_div_le (univ \ O).card 2
end P2MHole04_5511da61

-- (L_subT) a half-size subset T' of the (large) even part T.
lemma L_subT {V : Type*} [Fintype V] [DecidableEq V]
    (O : Finset V) (I : Finset V) (hT : 2 * #(I \ O) > #(univ \ O)) :
    ∃ T' : Finset V, T' ⊆ I \ O ∧ #T' = #(univ \ O) / 2 ∧ 2 * #T' ≤ #(univ \ O) := by
  (first | exact P2MHole04_5511da61.solution O I hT | (apply P2MHole04_5511da61.solution <;> assumption))

namespace P2MHole05_02242e44
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (O I : Finset V)
  (hT : (2 : ℕ) * #(I \ O) > #(univ \ O)) : #((univ \ O) \ (I \ O)) ≤ #(univ \ O) / (2 : ℕ) := by
  grind
end P2MHole05_02242e44

-- (L_Qle) the even-side leftover E \ T is at most half of E.
lemma L_Qle {V : Type*} [Fintype V] [DecidableEq V]
    (O : Finset V) (I : Finset V) (hT : 2 * #(I \ O) > #(univ \ O)) :
    #((univ \ O) \ (I \ O)) ≤ #(univ \ O) / 2 := by
  (first | exact P2MHole05_02242e44.solution O I hT | (apply P2MHole05_02242e44.solution <;> assumption))

namespace P2MHole06_5cd0d485
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (O I : Finset V)
  (hS : (2 : ℕ) * #(I ∩ O) > #O) : #(O \ (I ∩ O)) ≤ #O / (2 : ℕ) := by
  grind
end P2MHole06_5cd0d485

-- (L_Rle) the odd-side leftover O \ S is at most half of O.
lemma L_Rle {V : Type*} [Fintype V] [DecidableEq V]
    (O : Finset V) (I : Finset V) (hS : 2 * #(I ∩ O) > #O) :
    #(O \ (I ∩ O)) ≤ #O / 2 := by
  (first | exact P2MHole06_5cd0d485.solution O I hS | (apply P2MHole06_5cd0d485.solution <;> assumption))

namespace P2MHole07_08f7f3b5
theorem solution (α : ℝ) (hα : (0 : ℝ) < α) (a0 b0 : ℕ) (hO : ((1 : ℝ) + α) * ↑a0 ≤ ↑b0)
  (hE : ((1 : ℝ) + α) * ↑b0 ≤ ↑a0) (ha : (0 : ℕ) < a0) (hb : (0 : ℕ) < b0) : False := by
  have ha0 : (0 : ℝ) < ↑a0 := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < ↑b0 := Nat.cast_pos.mpr hb
  have hab : (a0 : ℝ) < (b0 : ℝ) := by
    calc
      ↑a0 < ↑a0 + α * ↑a0 := lt_add_of_pos_right _ (mul_pos hα ha0)
      _ = (1 + α) * ↑a0 := by ring
      _ ≤ ↑b0 := hO
  have hba : (b0 : ℝ) < (a0 : ℝ) := by
    calc
      ↑b0 < ↑b0 + α * ↑b0 := lt_add_of_pos_right _ (mul_pos hα hb0)
      _ = (1 + α) * ↑b0 := by ring
      _ ≤ ↑a0 := hE
  exact lt_irrefl _ (lt_trans hba hab)
end P2MHole07_08f7f3b5

-- (L_product) the numeric crux: the two strict expansion bounds cannot hold
-- on both sides at once (multiplying gives (1+α)^2 ≤ 1 with α > 0).
lemma L_product (α : ℝ) (hα : 0 < α) (a0 b0 : ℕ)
    (hO : (1 + α) * (a0 : ℝ) ≤ (b0 : ℝ)) (hE : (1 + α) * (b0 : ℝ) ≤ (a0 : ℝ))
    (ha : 0 < a0) (hb : 0 < b0) : False := by
  (first | exact P2MHole07_08f7f3b5.solution α hα a0 b0 hO hE ha hb | (apply P2MHole07_08f7f3b5.solution <;> assumption))

namespace P2MHole08_e89d2645
theorem solution (α : ℝ) (hα : (0 : ℝ) < α) (a0 b0 : ℕ) (hO : ((1 : ℝ) + α) * ↑a0 ≤ ↑b0)
  (hE : ((1 : ℝ) + α) * ↑b0 ≤ ↑a0) : a0 = (0 : ℕ) ∧ b0 = (0 : ℕ) := by
  have h1 : 0 < (1 : ℝ) + α := by linarith
  -- (1+α)^2 * a0 ≤ a0
  have h4 : ((1 : ℝ) + α) ^ 2 * ↑a0 ≤ ↑a0 := by
    calc
      ((1 : ℝ) + α) ^ 2 * ↑a0 = (1 + α) * ((1 + α) * ↑a0) := by ring
      _ ≤ (1 + α) * ↑b0 := by gcongr
      _ ≤ ↑a0 := hE
  -- a0 = 0
  have ha0 : 0 ≤ (a0 : ℝ) := Nat.cast_nonneg a0
  have h1sq : 1 ≤ ((1 : ℝ) + α) ^ 2 := by nlinarith
  have hlo : (a0 : ℝ) ≤ ((1 : ℝ) + α) ^ 2 * (a0 : ℝ) := by
    have this : (1 : ℝ) * (a0 : ℝ) ≤ ((1 : ℝ) + α) ^ 2 * (a0 : ℝ) :=
      mul_le_mul_of_nonneg_right h1sq ha0
    rw [one_mul] at this
    exact this
  have hmid : ((1 : ℝ) + α) ^ 2 * (a0 : ℝ) = (a0 : ℝ) := le_antisymm h4 hlo
  have hdif : (((1 : ℝ) + α) ^ 2 - 1) * (a0 : ℝ) = 0 := by
    calc
      (((1 : ℝ) + α) ^ 2 - 1) * (a0 : ℝ) = ((1 + α) ^ 2) * (a0 : ℝ) - (a0 : ℝ) := by ring
      _ = 0 := by rw [hmid]; ring
  have hposdif : 0 < ((1 : ℝ) + α) ^ 2 - 1 := by nlinarith
  have ha0z : (a0 : ℝ) = 0 := by
    rcases mul_eq_zero.mp hdif with h | h
    · exfalso
      linarith [hposdif, h]
    · exact h
  have ha0n : a0 = 0 := by
    have h := ha0z
    rw [← Nat.cast_zero] at h
    exact (Nat.cast_inj.mp h)
  -- b0 = 0
  have hE0 : (1 + α) * (b0 : ℝ) ≤ (0 : ℝ) := by
    calc
      _ ≤ (a0 : ℝ) := hE
      _ = 0 := ha0z
  have hEpos : (0 : ℝ) ≤ (1 + α) * (b0 : ℝ) := by
    apply mul_nonneg
    · linarith
    · exact Nat.cast_nonneg b0
  have hb0mul : (1 + α) * (b0 : ℝ) = (0 : ℝ) := le_antisymm hE0 hEpos
  have hb0z : (b0 : ℝ) = 0 := by
    by_contra hne
    have hb : 0 < (b0 : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg b0) (Ne.symm hne)
    have : 0 < (1 + α) * (b0 : ℝ) := mul_pos h1 hb
    linarith [hb0mul, this]
  have hb0n : b0 = 0 := by
    have h := hb0z
    rw [← Nat.cast_zero] at h
    exact (Nat.cast_inj.mp h)
  exact ⟨ha0n, hb0n⟩
end P2MHole08_e89d2645

-- (L_small) from (1+α)a0 ≤ b0 and (1+α)b0 ≤ a0 with α > 0, neither a0 nor
-- b0 can be positive: one half being empty forces both to be empty.
lemma L_small (α : ℝ) (hα : 0 < α) (a0 b0 : ℕ)
    (hO : (1 + α) * (a0 : ℝ) ≤ (b0 : ℝ)) (hE : (1 + α) * (b0 : ℝ) ≤ (a0 : ℝ)) :
    a0 = 0 ∧ b0 = 0 := by
  (first | exact P2MHole08_e89d2645.solution α hα a0 b0 hO hE | (apply P2MHole08_e89d2645.solution <;> assumption))

namespace P2MHole09_915588b4
universe u_1
theorem solution {V : Type u_1} [inst : Fintype V] [inst_1 : DecidableEq V] (O : Finset V) :
  #O + #(univ \ O) = Fintype.card V := by
  grind only [card_add_card_compl, card_univ_sdiff, card_compl]
end P2MHole09_915588b4

-- (L_card_sum) the two partition classes fill V.
lemma L_card_sum {V : Type*} [Fintype V] [DecidableEq V] (O : Finset V) :
    #O + #(univ \ O) = Fintype.card V := by
  (first | exact P2MHole09_915588b4.solution O | (apply P2MHole09_915588b4.solution <;> assumption))

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (O : Finset V) (α : ℝ) (hα : 0 < α) (hn : 3 ≤ Fintype.card V)
    (hbip : IsBipartiteWrt G O) (hG : IsBipExpander G O α)
    (I : Finset V) (hI : IsIndep G I) :
    2 * #(I ∩ O) ≤ #O ∨ 2 * #(I \ O) ≤ #(univ \ O) := by
  by_contra hneg
  push Not at hneg
  have hS : 2 * #(I ∩ O) > #O := hneg.1
  have hT : 2 * #(I \ O) > #(univ \ O) := hneg.2
  set a0 := #O / 2 with ha0
  set b0 := #(univ \ O) / 2 with hb0
  obtain ⟨S', hs', hcS, h2S⟩ := L_subS O I hS
  obtain ⟨T', ht', hcT, h2T⟩ := L_subT O I hT
  have hsubO : S' ⊆ O := Finset.Subset.trans hs' Finset.inter_subset_right
  have hIE : I \ O ⊆ univ \ O := by
    intro v hv
    rw [Finset.mem_sdiff]
    have hv' := Finset.mem_sdiff.mp hv
    exact ⟨Finset.mem_univ v, hv'.2⟩
  have hsubE : T' ⊆ univ \ O := Finset.Subset.trans ht' hIE
  have hexpO : (1 + α) * (#S' : ℝ) ≤ (#(vertexBoundary G S') : ℝ) := hG.1 S' hsubO h2S
  have hexpE : (1 + α) * (#T' : ℝ) ≤ (#(vertexBoundary G T') : ℝ) := hG.2 T' hsubE h2T
  have hbO : vertexBoundary G S' ⊆ (univ \ O) \ (I \ O) := L_bnd_S G O hbip I hI S' hs'
  have hbT : vertexBoundary G T' ⊆ O \ (I ∩ O) := L_bnd_T G O hbip I hI T' ht'
  have hq : #((univ \ O) \ (I \ O)) ≤ b0 := by simpa [hb0] using (L_Qle O I hT)
  have hr : #(O \ (I ∩ O)) ≤ a0 := by simpa [ha0] using (L_Rle O I hS)
  have hOineq : (1 + α) * (a0 : ℝ) ≤ (b0 : ℝ) := by
    calc _ = (1 + α) * (#S' : ℝ) := by rw [ha0, hcS]
         _ ≤ (#(vertexBoundary G S') : ℝ) := hexpO
         _ ≤ (#((univ \ O) \ (I \ O)) : ℝ) := by exact_mod_cast (card_le_card hbO)
         _ ≤ (b0 : ℝ) := by exact_mod_cast hq
  have hEineq : (1 + α) * (b0 : ℝ) ≤ (a0 : ℝ) := by
    calc _ = (1 + α) * (#T' : ℝ) := by rw [hb0, hcT]
         _ ≤ (#(vertexBoundary G T') : ℝ) := hexpE
         _ ≤ (#(O \ (I ∩ O)) : ℝ) := by exact_mod_cast (card_le_card hbT)
         _ ≤ (a0 : ℝ) := by exact_mod_cast hr
  by_cases hboth : a0 > 0 ∧ b0 > 0
  · exact L_product α hα a0 b0 hOineq hEineq hboth.1 hboth.2
  · obtain ⟨hA0, hB0⟩ := L_small α hα a0 b0 hOineq hEineq
    have hO1 : #O ≤ 1 := by
      have hd : #O / 2 = 0 := by rw [← ha0]; exact hA0
      omega
    have hE1 : #(univ \ O) ≤ 1 := by
      have hd : #(univ \ O) / 2 = 0 := by rw [← hb0]; exact hB0
      omega
    have hsum : Fintype.card V ≤ 2 := by
      rw [← L_card_sum O]
      exact Nat.add_le_add hO1 hE1
    linarith [hn]
