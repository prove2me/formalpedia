-- Prove2me | solution 1 for MixedPB.theorem_4_equal_split_mes_style_violations_mod
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:39:57.62441+00:00
-- url     : https://prove2.me/submissions/60d93b71-c165-4f4b-ab3d-6aac14da5075

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_5d.hex_ee.Def_MixedPB_AdverseMethod

set_option autoImplicit false

namespace MixedPB

section T4Common

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem t4_card_filter_ge (N a : ℕ) :
    (Finset.univ.filter (fun j : Fin N => a ≤ j.val)).card = N - a := by
  have : (Finset.univ.filter (fun j : Fin N => a ≤ j.val)).map Fin.valEmbedding =
      Finset.Ico a N := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact ⟨h1, b.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

/-- Rebalancing optimality when all endowments are equal. -/
theorem t4_rebalanced_of_const (I : Instance n P) (α L : ℝ) (π b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * I.budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced I α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨⟨0, I.n_pos⟩, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have h1 : ∑ _i : Fin n, L' ≤ ∑ i : Fin n, (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin n, (π i + b' i) = ∑ i : Fin n, (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 hn

noncomputable def t4Next (I : Instance n P) (p : P) (s : MESStyleState n P) (ρ : ℝ) :
    MESStyleState n P :=
  ⟨insert p s.processed,
      fun i => if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * I.cost p)
        else s.remaining i,
      fun i => if i ∈ supporters I p then s.paid i + min (s.remaining i) (ρ * I.cost p)
        else s.paid i⟩

theorem t4_mesStyle_step (I : Instance n P) (p : P) (s : MESStyleState n P) (ρ : ℝ)
    (hp : p ∉ s.processed)
    (hfund : I.cost p ≤ ∑ i ∈ supporters I p, s.remaining i)
    (hrate : MESRate I I.cost ⟨s.processed, s.remaining⟩ p ρ) :
    MESStyleStep I p s (t4Next I p s ρ) :=
  ⟨hp, rfl, Or.inl ⟨hfund, ρ, hrate, rfl, rfl⟩⟩

/-- A MES-Style step for a project with a single supporter who can pay it in full. -/
theorem t4_single_step (I : Instance n P) (p : P) (s : MESStyleState n P) (v : Fin n)
    (hsup : supporters I p = {v}) (hp : p ∉ s.processed) (hr : I.cost p ≤ s.remaining v) :
    MESStyleStep I p s ⟨insert p s.processed,
      Function.update s.remaining v (s.remaining v - I.cost p),
      Function.update s.paid v (s.paid v + I.cost p)⟩ := by
  refine ⟨hp, rfl, Or.inl ⟨by rw [hsup, Finset.sum_singleton]; exact hr, 1,
    ⟨zero_le_one, by rw [hsup, Finset.sum_singleton, one_mul, min_eq_right hr]⟩, ?_, ?_⟩⟩
  · funext i; rw [hsup]
    by_cases h : i = v
    · subst h; simp [min_eq_right hr]
    · simp [h, Function.update_of_ne h]
  · funext i; rw [hsup]
    by_cases h : i = v
    · subst h; simp [min_eq_right hr]
    · simp [h, Function.update_of_ne h]

end T4Common

end MixedPB

namespace MixedPB

namespace T4

noncomputable def xT (k : ℕ) : ℝ := 1 / (10 * ((k : ℝ) + 1))

theorem xT_pos (k : ℕ) : 0 < xT k := by unfold xT; positivity

/-- number of tiny projects -/
abbrev KT (k : ℕ) : ℕ := 11 * (k + 1)

theorem KT_mul_xT (k : ℕ) : (KT k : ℝ) * xT k = 11 / 10 := by
  unfold xT KT; push_cast; field_simp

/-- Instance 2: voters 0,1 each approve an own project (0 resp. 1) and all tiny projects
(indices ≥ 2); voters 2,3,4 approve nothing. -/
noncomputable def I2 (k : ℕ) : Instance 5 (Fin (KT k + 2)) where
  budget := 5
  approvals := fun i => Finset.univ.filter (fun j : Fin (KT k + 2) =>
      (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) ∨ (i.val < 2 ∧ 2 ≤ j.val))
  cost := fun j => if j.val < 2 then 1 else xT k
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun j => by
    show 0 < (if j.val < 2 then (1 : ℝ) else xT k)
    split_ifs
    · norm_num
    · exact xT_pos k
  support_nonempty := fun j => by
    by_cases h : j.val < 2
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega

theorem I2_mem (k : ℕ) (i : Fin 5) (j : Fin (KT k + 2)) :
    j ∈ (I2 k).approvals i ↔
      (i.val = 0 ∧ j.val = 0) ∨ (i.val = 1 ∧ j.val = 1) ∨ (i.val < 2 ∧ 2 ≤ j.val) := by
  simp [I2]

theorem I2_cost_lt (k : ℕ) (j : Fin (KT k + 2)) (h : j.val < 2) : (I2 k).cost j = 1 := by
  show (if j.val < 2 then (1 : ℝ) else xT k) = 1
  rw [if_pos h]

theorem I2_cost_ge (k : ℕ) (j : Fin (KT k + 2)) (h : 2 ≤ j.val) : (I2 k).cost j = xT k := by
  show (if j.val < 2 then (1 : ℝ) else xT k) = xT k
  rw [if_neg (by omega)]

def P02 (k : ℕ) : Finset (Fin (KT k + 2)) := Finset.univ.filter (fun j => j.val < 2)
def T2 (k : ℕ) : Finset (Fin (KT k + 2)) := Finset.univ.filter (fun j => 2 ≤ j.val)

theorem costSet_P02 (k : ℕ) : costSet (I2 k) (P02 k) = 2 := by
  have : P02 k = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext j; simp only [P02, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [this, costSet, Finset.sum_pair (by simp [Fin.ext_iff])]
  rw [I2_cost_lt k _ (by simp), I2_cost_lt k _ (by simp)]; norm_num

theorem card_T2 (k : ℕ) : (T2 k).card = KT k := by
  unfold T2; rw [t4_card_filter_ge]; omega

theorem costSet_sub_T2 (k : ℕ) (Q : Finset (Fin (KT k + 2))) (hQ : Q ⊆ T2 k) :
    costSet (I2 k) Q = Q.card * xT k := by
  unfold costSet
  rw [Finset.sum_congr rfl (fun j hj => I2_cost_ge k j
    (by have := hQ hj; simp [T2] at this; exact this)), Finset.sum_const, nsmul_eq_mul]

theorem costSet_T2 (k : ℕ) : costSet (I2 k) (T2 k) = 11 / 10 := by
  rw [costSet_sub_T2 k _ subset_rfl, card_T2, KT_mul_xT]

def π2 : Fin 5 → ℝ := fun i => if i.val < 2 then 1 else 0
def b2 : Fin 5 → ℝ := fun i => if i.val < 2 then 0 else 1

theorem equalSplit_I2 (k : ℕ) : IsEqualSplitPayment (I2 k) (P02 k) π2 := by
  funext i
  unfold equalSplitPayment π2
  by_cases hi : i.val < 2
  · rw [if_pos hi]
    have hset : P02 k ∩ (I2 k).approvals i = {⟨i.val, by omega⟩} := by
      ext j; simp only [Finset.mem_inter, P02, Finset.mem_filter, Finset.mem_univ, true_and,
        I2_mem, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hset, Finset.sum_singleton, I2_cost_lt k _ (by simp; omega)]
    have hsup : supporters (I2 k) ⟨i.val, by omega⟩ = {i} := by
      ext i'; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I2_mem,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hsup]; simp
  · rw [if_neg hi]
    have hset : P02 k ∩ (I2 k).approvals i = ∅ := by
      ext j; simp only [Finset.mem_inter, P02, Finset.mem_filter, Finset.mem_univ, true_and,
        I2_mem, Finset.notMem_empty, iff_false]; omega
    rw [hset, Finset.sum_empty]

theorem profile_I2 (k : ℕ) : IsPreallocationProfile (I2 k) (P02 k) (3 / 5) π2 b2 := by
  refine ⟨by norm_num, ⟨fun i => by unfold π2; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · rw [costSet_P02]; simp only [Fin.sum_univ_five, π2]; norm_num
  · apply t4_rebalanced_of_const (I2 k) (3 / 5) 1 π2 b2
    · intro i; unfold b2; split_ifs <;> norm_num
    · simp [b2, Fin.sum_univ_five, I2]; norm_num
    · intro i; unfold π2 b2; split_ifs <;> norm_num

theorem supporters_I2_T (k : ℕ) (j : Fin (KT k + 2)) (hj : 2 ≤ j.val) (i : Fin 5)
    (hi : i ∈ supporters (I2 k) j) : i.val < 2 := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I2_mem] at hi
  omega

theorem terminal_I2 (k : ℕ) : MESTerminal (I2 k) ⟨P02 k, b2⟩ := by
  intro j hj
  have hj2 : 2 ≤ j.val := by simp [P02] at hj; omega
  unfold SupporterFunds
  rw [Finset.sum_eq_zero (fun i hi => by
    show b2 i = 0
    unfold b2; rw [if_pos (supporters_I2_T k j hj2 i hi)])]
  rw [I2_cost_ge k j hj2]; exact xT_pos k

theorem mes_I2 (k : ℕ) : IsCostMESOutcome (I2 k) (P02 k) b2 (P02 k) :=
  ⟨⟨P02 k, b2⟩, MESRun.refl _, terminal_I2 k, rfl⟩

theorem not_ejrk_I2 (k : ℕ) : ¬ EJRk (I2 k) (3 / 5) k (P02 k) := by
  intro h
  have hcoh : IsCohesive (I2 k) (3 / 5) (Finset.univ.filter (fun i : Fin 5 => i.val < 2)) (T2 k) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro j hj
      simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and, I2_mem]
      intro i hi
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      omega
    · rw [costSet_T2]
      have : (Finset.univ.filter (fun i : Fin 5 => i.val < 2)).card = 2 := by decide
      rw [this]; simp [I2]; norm_num
  rcases h _ _ hcoh with h1 | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · have hint : T2 k ∩ P02 k = ∅ := by
      ext j; simp only [T2, P02, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; omega
    rw [hint, card_T2] at h1
    simp at h1; push_cast at h1; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hQT : Q ⊆ T2 k := by
      intro j hj
      have := hQ hj
      simp only [Finset.mem_sdiff, I2_mem, P02, Finset.mem_filter, Finset.mem_univ,
        true_and] at this
      simp only [T2, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [costSet_T2, costSet_sub_T2 k Q hQT] at hlt
    have hsat : costSatisfaction (I2 k) i (P02 k) = 1 := by
      unfold costSatisfaction
      have hset : P02 k ∩ (I2 k).approvals i = {⟨i.val, by omega⟩} := by
        ext j; simp only [Finset.mem_inter, P02, Finset.mem_filter, Finset.mem_univ, true_and,
          I2_mem, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, costSet, Finset.sum_singleton, I2_cost_lt k _ (by simp; omega)]
    rw [hsat] at hlt
    have hk : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
    have hx : (Q.card : ℝ) * xT k ≤ k * xT k := mul_le_mul_of_nonneg_right hk (xT_pos k).le
    have : (k : ℝ) * xT k < 1 / 10 := by
      unfold xT
      rw [show (k : ℝ) * (1 / (10 * ((k : ℝ) + 1))) = k / (10 * (k + 1)) by ring]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

theorem supporters_I2_own (k : ℕ) (a : ℕ) (ha : a < 2) :
    supporters (I2 k) ⟨a, by omega⟩ = {⟨a, by omega⟩} := by
  ext i'; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I2_mem,
    Finset.mem_singleton, Fin.ext_iff]; omega

theorem mesStyle_I2 (k : ℕ) : IsMESStylePayment (I2 k) 5 (P02 k) π2 := by
  have hs0 := supporters_I2_own k 0 (by norm_num)
  have hs1 := supporters_I2_own k 1 (by norm_num)
  have hc0 := I2_cost_lt k ⟨0, by omega⟩ (by simp)
  have hc1 := I2_cost_lt k ⟨1, by omega⟩ (by simp)
  have st1 := t4_single_step (I2 k) ⟨0, by omega⟩ (mesStyleStart 5) ⟨0, by omega⟩ hs0
    (by simp [mesStyleStart]) (by rw [hc0]; simp [mesStyleStart])
  refine ⟨_, MESStyleRun.step _ _ _ _ st1 (MESStyleRun.step _ _ _ _
    (t4_single_step (I2 k) ⟨1, by omega⟩ _ ⟨1, by omega⟩ hs1 ?h1 ?h2) (MESStyleRun.refl _)),
    ?_, ?_⟩
  case h1 =>
    simp [mesStyleStart]
  case h2 =>
    rw [hc1]; simp [mesStyleStart, Function.update_apply]
  · ext j; simp only [mesStyleStart, P02, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and, Fin.ext_iff, Fin.val_mk, Finset.notMem_empty, or_false]; omega
  · funext i
    simp only [hc0, hc1, mesStyleStart]
    fin_cases i <;> simp [Function.update_apply, π2]

end T4

end MixedPB

namespace MixedPB

namespace T4

def A3 : Fin 6 → Finset (Fin 7) := ![{0, 3, 4, 5, 6}, {1, 3, 4, 5, 6}, {2, 3, 4, 5, 6}, ∅, ∅, ∅]
noncomputable def c3 : Fin 7 → ℝ := ![2, 2, 2, 8, 8, 8, 14]

theorem c3_pos (j : Fin 7) : 0 < c3 j := by fin_cases j <;> simp [c3]

/-- Instance 3: voters 0,1,2 each approve an own project (cost 2), three projects of cost 8 and
one project of cost 14; voters 3,4,5 approve nothing. -/
noncomputable def I3 : Instance 6 (Fin 7) where
  budget := 54
  approvals := A3
  cost := c3
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := c3_pos
  support_nonempty := by decide

theorem I3_approvals : I3.approvals = A3 := rfl
theorem I3_cost : I3.cost = c3 := rfl
theorem I3_budget : I3.budget = 54 := rfl

theorem I3_supp_card (j : Fin 7) : (supporters I3 j).card = if j.val < 3 then 1 else 3 := by
  fin_cases j <;> decide

theorem I3_supp_big (j : Fin 7) (hj : 3 ≤ j.val) : supporters I3 j = {0, 1, 2} := by
  fin_cases j <;> (try simp at hj) <;> decide

def P03 : Finset (Fin 7) := {0, 1, 2}
def Pstar3 : Finset (Fin 7) := {0, 1, 2, 6}
def T3 : Finset (Fin 7) := {3, 4, 5}
def π3 : Fin 6 → ℝ := ![2, 2, 2, 0, 0, 0]
noncomputable def b3 : Fin 6 → ℝ := ![7, 7, 7, 9, 9, 9]

theorem costSet_P03 : costSet I3 P03 = 6 := by
  simp [costSet, P03, I3_cost, c3, Finset.sum_insert]; norm_num

theorem equalSplit_I3 : IsEqualSplitPayment I3 P03 π3 := by
  funext i
  unfold equalSplitPayment
  fin_cases i
  all_goals
    simp only [I3_supp_card, I3_cost, I3_approvals]
    simp [P03, A3, c3, π3, Finset.sum_insert]
    try norm_num

theorem costSet_nonneg' {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] (I : Instance n P)
    (S : Finset P) : 0 ≤ costSet I S :=
  Finset.sum_nonneg fun p _ => (I.cost_pos p).le

theorem I3_afford (S : Finset (Fin 7)) (q : Fin 7) (h : AffordableAt I3 6 S q) : q.val < 3 := by
  by_contra hq
  have h1 := h.2
  have h2 := costSet_nonneg' I3 S
  have h3 : 8 ≤ I3.cost q := by
    rw [I3_cost]; fin_cases q <;> simp at hq <;> simp [c3] <;> norm_num
  linarith

theorem I3_large (S : Finset (Fin 7)) (p : Fin 7) (hp : p.val < 3) (hpS : p ∉ S)
    (hc : costSet I3 S + 2 ≤ 6) : LargeProjectTie I3 6 S p := by
  have hcp : I3.cost p = 2 := by rw [I3_cost]; fin_cases p <;> simp at hp <;> simp [c3]
  refine ⟨⟨⟨hpS, by rw [hcp]; exact hc⟩, fun q hq => ?_⟩, fun q hq => ?_⟩
  · rw [I3_supp_card, I3_supp_card, if_pos (I3_afford S q hq), if_pos hp]
  · have := I3_afford S q hq.1
    rw [hcp, I3_cost]; fin_cases q <;> simp at this <;> simp [c3]

theorem greedy_I3 : IsLargeTieGreedyOutcome I3 6 ∅ P03 := by
  have hfin : insert (2 : Fin 7) (insert 1 (insert 0 ∅)) = P03 := by decide
  refine LargeTieGreedyRun.step _ _ 0 (I3_large _ 0 (by simp) (by simp) (by simp [costSet]; norm_num))
    (LargeTieGreedyRun.step _ _ 1 (I3_large _ 1 (by simp) (by decide)
      (by simp [costSet, I3_cost, c3]; norm_num))
    (LargeTieGreedyRun.step _ _ 2 (I3_large _ 2 (by simp) (by decide)
      (by simp [costSet, I3_cost, c3, Finset.sum_insert]; norm_num)) ?_))
  rw [hfin]
  apply LargeTieGreedyRun.stop
  intro p hp
  rw [costSet_P03]
  linarith [I3.cost_pos p]

theorem profile_I3 : IsPreallocationProfile I3 P03 (8 / 9) π3 b3 := by
  refine ⟨by norm_num, ⟨fun i => by fin_cases i <;> simp [π3], ?_⟩, ?_⟩
  · rw [costSet_P03]; simp [π3, Fin.sum_univ_succ]; norm_num
  · apply t4_rebalanced_of_const I3 (8 / 9) 9 π3 b3
    · intro i; fin_cases i <;> simp [b3]
    · simp [b3, Fin.sum_univ_succ, I3_budget]; norm_num
    · intro i; fin_cases i <;> simp [π3, b3] <;> norm_num

theorem I3_rate_ge (s : MESState 6 (Fin 7)) (q : Fin 7) (hq : 3 ≤ q.val) (σ : ℝ)
    (h : MESRate I3 I3.cost s q σ) : 1 / 3 ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [I3_supp_big q hq] at hsum
  have hle : ∑ i ∈ ({0, 1, 2} : Finset (Fin 6)), min (s.remaining i) (σ * I3.cost q) ≤
      ∑ _i ∈ ({0, 1, 2} : Finset (Fin 6)), σ * I3.cost q :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, Finset.sum_const] at hle
  have hcard : ({0, 1, 2} : Finset (Fin 6)).card = 3 := by decide
  rw [hcard, nsmul_eq_mul] at hle
  push_cast at hle
  have hc := I3.cost_pos q
  by_contra hlt; push_neg at hlt
  have : (3 : ℝ) * (σ * I3.cost q) < I3.cost q := by nlinarith
  linarith

noncomputable def s3 : MESState 6 (Fin 7) := ⟨P03, b3⟩

theorem I3_purch_ge (q : Fin 7) (h : MESPurchasable I3 s3 q) : 3 ≤ q.val := by
  have := h.1
  simp only [s3, P03] at this
  fin_cases q <;> simp at this ⊢

theorem I3_rate6 : MESRate I3 I3.cost s3 6 (1 / 3) := by
  refine ⟨by norm_num, ?_⟩
  rw [I3_supp_big 6 (by simp)]
  simp [s3, b3, I3_cost, c3, Finset.sum_insert]; norm_num

theorem I3_select : MESSelectsLarge I3 I3.cost s3 6 (1 / 3) := by
  refine ⟨⟨⟨by decide, ?_⟩, ⟨I3_rate6, fun q hq => I3_rate_ge s3 6 (by simp) q hq⟩, ?_⟩, ?_⟩
  · unfold SupporterFunds; rw [I3_supp_big 6 (by simp)]
    simp [s3, b3, I3_cost, c3, Finset.sum_insert]; norm_num
  · intro q σ hq hσ
    exact I3_rate_ge s3 q (I3_purch_ge q hq) σ hσ.1
  · intro q σ _ _ _
    rw [I3_cost]; fin_cases q <;> simp [c3] <;> norm_num

theorem mes_I3 : IsLargeTieMESOutcome I3 I3.cost P03 b3 Pstar3 := by
  refine ⟨mesNext I3 I3.cost s3 6 (1 / 3),
    LargeTieMESRun.step s3 _ _ 6 (1 / 3) I3_select rfl (LargeTieMESRun.refl _), ?_, ?_⟩
  · intro p hp
    have hp' : 3 ≤ p.val ∧ p.val < 6 := by
      simp only [mesNext, s3, P03] at hp
      fin_cases p <;> simp at hp ⊢
    unfold SupporterFunds
    rw [I3_supp_big p hp'.1]
    simp only [mesNext, s3]
    rw [I3_supp_big 6 (by simp)]
    have hcp : I3.cost p = 8 := by
      rw [I3_cost]; fin_cases p <;> simp at hp' <;> simp [c3]
    rw [hcp]
    simp [b3, I3_cost, c3, Finset.sum_insert]; norm_num
  · simp [mesNext, s3, P03, Pstar3]; decide

theorem not_ejr1_I3 : ¬ EJRk I3 (8 / 9) 1 Pstar3 := by
  intro h
  have hcoh : IsCohesive I3 (8 / 9) {0, 1, 2} T3 := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · rw [commonApproved, I3_approvals]; decide
    · simp [costSet, T3, I3_cost, c3, Finset.sum_insert, I3_budget]; norm_num
  rcases h _ _ hcoh with h1 | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · have : (T3 ∩ Pstar3).card = 0 := by decide
    rw [this] at h1
    have : T3.card = 3 := by decide
    rw [this] at h1; norm_num at h1
  · have hT : costSet I3 T3 = 24 := by
      simp [costSet, T3, I3_cost, c3, Finset.sum_insert]; norm_num
    have hsat : costSatisfaction I3 i Pstar3 = 16 := by
      unfold costSatisfaction costSet
      rw [I3_approvals, I3_cost]
      fin_cases i <;> simp at hi <;> simp [Pstar3, A3, c3, Finset.sum_insert] <;> norm_num
    have hQc : costSet I3 Q ≤ 8 := by
      have hle : ∀ a ∈ Q, I3.cost a = 8 := by
        intro a ha
        have := hQ ha
        rw [Finset.mem_sdiff, I3_approvals] at this
        rw [I3_cost]
        fin_cases i <;> simp at hi <;> fin_cases a <;> simp [A3, Pstar3] at this <;> simp [c3]
      unfold costSet
      rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
      have : (Q.card : ℝ) ≤ 1 := by exact_mod_cast hQk
      linarith
    rw [hT, hsat] at hlt
    linarith

end T4

end MixedPB

namespace MixedPB

namespace T4

/-- Instance 1: voters 0,1 (common), 2,3 (victims), 4..8 (empty-handed). Project 0 (`h`) is
approved by {0,1}; project 1 (`g₁`) by {0,1,2}; project 2 (`g₂`) by {0,1,3}; projects ≥ 3 are
tiny projects approved by {2,3}. -/
noncomputable def I1 (k : ℕ) : Instance 9 (Fin (KT k + 3)) where
  budget := 9
  approvals := fun i => Finset.univ.filter (fun j : Fin (KT k + 3) =>
      (i.val < 2 ∧ j.val < 3) ∨ (i.val = 2 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨
        (i.val = 3 ∧ (j.val = 2 ∨ 3 ≤ j.val)))
  cost := fun j => if j.val = 0 then 2 else if j.val < 3 then 1 else xT k
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun j => by
    show 0 < (if j.val = 0 then (2 : ℝ) else if j.val < 3 then 1 else xT k)
    split_ifs
    · norm_num
    · norm_num
    · exact xT_pos k
  support_nonempty := fun j => by
    by_cases h : j.val < 3
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · refine ⟨⟨2, by omega⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega

theorem I1_mem (k : ℕ) (i : Fin 9) (j : Fin (KT k + 3)) :
    j ∈ (I1 k).approvals i ↔ (i.val < 2 ∧ j.val < 3) ∨ (i.val = 2 ∧ (j.val = 1 ∨ 3 ≤ j.val)) ∨
        (i.val = 3 ∧ (j.val = 2 ∨ 3 ≤ j.val)) := by
  simp [I1]

theorem I1_cost (k : ℕ) (j : Fin (KT k + 3)) :
    (I1 k).cost j = if j.val = 0 then 2 else if j.val < 3 then 1 else xT k := rfl

def ph (k : ℕ) : Fin (KT k + 3) := ⟨0, by omega⟩
def pg1 (k : ℕ) : Fin (KT k + 3) := ⟨1, by omega⟩
def pg2 (k : ℕ) : Fin (KT k + 3) := ⟨2, by omega⟩

theorem cost_ph (k : ℕ) : (I1 k).cost (ph k) = 2 := by simp [I1_cost, ph]
theorem cost_pg1 (k : ℕ) : (I1 k).cost (pg1 k) = 1 := by simp [I1_cost, pg1]
theorem cost_pg2 (k : ℕ) : (I1 k).cost (pg2 k) = 1 := by simp [I1_cost, pg2]
theorem cost_T1 (k : ℕ) (j : Fin (KT k + 3)) (hj : 3 ≤ j.val) : (I1 k).cost j = xT k := by
  rw [I1_cost, if_neg (by omega), if_neg (by omega)]

theorem supp_ph (k : ℕ) : supporters (I1 k) (ph k) = {0, 1} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I1_mem, ph]
  fin_cases i <;> simp
theorem supp_pg1 (k : ℕ) : supporters (I1 k) (pg1 k) = {0, 1, 2} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I1_mem, pg1]
  fin_cases i <;> simp
theorem supp_pg2 (k : ℕ) : supporters (I1 k) (pg2 k) = {0, 1, 3} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I1_mem, pg2]
  fin_cases i <;> simp
theorem supp_T1 (k : ℕ) (j : Fin (KT k + 3)) (hj : 3 ≤ j.val) :
    supporters (I1 k) j = {2, 3} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, I1_mem]
  fin_cases i <;> simp <;> omega

theorem card_supp_I1 (k : ℕ) (j : Fin (KT k + 3)) :
    (supporters (I1 k) j).card = if j.val = 1 ∨ j.val = 2 then 3 else 2 := by
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ 3 ≤ j.val by omega) with h | h | h | h
  · have : j = ph k := Fin.ext h
    subst this; rw [supp_ph]; simp [ph]
  · have : j = pg1 k := Fin.ext h
    subst this; rw [supp_pg1]; simp [pg1]
  · have : j = pg2 k := Fin.ext h
    subst this; rw [supp_pg2]; simp [pg2]
  · rw [supp_T1 k j h, if_neg (by omega)]; decide

def P01 (k : ℕ) : Finset (Fin (KT k + 3)) := Finset.univ.filter (fun j => j.val < 3)
def T1 (k : ℕ) : Finset (Fin (KT k + 3)) := Finset.univ.filter (fun j => 3 ≤ j.val)

theorem P01_eq (k : ℕ) : P01 k = insert (ph k) (insert (pg2 k) (insert (pg1 k) ∅)) := by
  ext j; simp only [P01, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, ph, pg1, pg2, Finset.notMem_empty, or_false]; omega

theorem costSet_P01 (k : ℕ) : costSet (I1 k) (P01 k) = 4 := by
  rw [P01_eq, costSet, Finset.sum_insert (by simp [ph, pg1, pg2, Fin.ext_iff]),
    Finset.sum_insert (by simp [pg1, pg2, Fin.ext_iff]), Finset.sum_insert (by simp),
    Finset.sum_empty, cost_ph, cost_pg1, cost_pg2]; norm_num

theorem card_T1 (k : ℕ) : (T1 k).card = KT k := by
  unfold T1; rw [t4_card_filter_ge]; omega

theorem costSet_sub_T1 (k : ℕ) (Q : Finset (Fin (KT k + 3))) (hQ : Q ⊆ T1 k) :
    costSet (I1 k) Q = Q.card * xT k := by
  unfold costSet
  rw [Finset.sum_congr rfl (fun j hj => cost_T1 k j
    (by have := hQ hj; simp [T1] at this; exact this)), Finset.sum_const, nsmul_eq_mul]

theorem costSet_T1 (k : ℕ) : costSet (I1 k) (T1 k) = 11 / 10 := by
  rw [costSet_sub_T1 k _ subset_rfl, card_T1, KT_mul_xT]

theorem xT_le_two (k : ℕ) : xT k ≤ 2 := by
  unfold xT
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Greedy step choosing `g₁` or `g₂` (support 3, the maximum). -/
theorem I1_large_g (k : ℕ) (S : Finset (Fin (KT k + 3))) (p : Fin (KT k + 3))
    (hp : p.val = 1 ∨ p.val = 2) (hpS : p ∉ S) (hc : costSet (I1 k) S + 1 ≤ 4) :
    LargeProjectTie (I1 k) 4 S p := by
  have hcp : (I1 k).cost p = 1 := by rw [I1_cost, if_neg (by omega), if_pos (by omega)]
  have hcardp : (supporters (I1 k) p).card = 3 := by rw [card_supp_I1, if_pos hp]
  refine ⟨⟨⟨hpS, by rw [hcp]; exact hc⟩, fun q _ => ?_⟩, fun q hq => ?_⟩
  · rw [hcardp, card_supp_I1]; split_ifs <;> norm_num
  · have h1 := hq.2 p ⟨hpS, by rw [hcp]; exact hc⟩
    rw [hcardp, card_supp_I1] at h1
    have hq12 : q.val = 1 ∨ q.val = 2 := by
      by_contra hn; rw [if_neg hn] at h1; omega
    rw [hcp, I1_cost, if_neg (by omega), if_pos (by omega)]

theorem I1_large_h (k : ℕ) :
    LargeProjectTie (I1 k) 4 (insert (pg2 k) (insert (pg1 k) ∅)) (ph k) := by
  have hS : costSet (I1 k) (insert (pg2 k) (insert (pg1 k) ∅)) = 2 := by
    rw [costSet, Finset.sum_insert (by simp [pg1, pg2, Fin.ext_iff]), Finset.sum_insert (by simp),
      Finset.sum_empty, cost_pg1, cost_pg2]; norm_num
  have hnot : ∀ q : Fin (KT k + 3),
      q ∉ insert (pg2 k) (insert (pg1 k) (∅ : Finset (Fin (KT k + 3)))) →
      ¬ (q.val = 1 ∨ q.val = 2) := by
    intro q hq hq12
    apply hq
    rcases hq12 with h | h
    · rw [show q = pg1 k from Fin.ext h]; simp
    · rw [show q = pg2 k from Fin.ext h]; simp
  refine ⟨⟨⟨by simp [ph, pg1, pg2, Fin.ext_iff], by rw [hS, cost_ph]; norm_num⟩,
    fun q hq => ?_⟩, fun q hq => ?_⟩
  · rw [card_supp_I1, card_supp_I1, if_neg (hnot q hq.1), if_neg (by simp [ph])]
  · have hq' := hnot q hq.1.1
    rw [cost_ph, I1_cost]
    split_ifs
    · norm_num
    · omega
    · exact xT_le_two k

theorem greedy_I1 (k : ℕ) : IsLargeTieGreedyOutcome (I1 k) 4 ∅ (P01 k) := by
  refine LargeTieGreedyRun.step _ _ (pg1 k)
    (I1_large_g k _ _ (Or.inl rfl) (by simp) (by simp [costSet]))
    (LargeTieGreedyRun.step _ _ (pg2 k)
      (I1_large_g k _ _ (Or.inr rfl) (by simp [pg1, pg2, Fin.ext_iff])
        (by rw [costSet, Finset.sum_insert (by simp), Finset.sum_empty, cost_pg1]; norm_num))
      (LargeTieGreedyRun.step _ _ (ph k) (I1_large_h k) ?_))
  rw [← P01_eq]
  apply LargeTieGreedyRun.stop
  intro p _
  rw [costSet_P01]
  linarith [(I1 k).cost_pos p]

def π1 : Fin 9 → ℝ := fun i => if i.val < 4 then 1 else 0
def b1 : Fin 9 → ℝ := fun i => if i.val < 4 then 0 else 1

theorem mesStyle_I1 (k : ℕ) : IsMESStylePayment (I1 k) 9 (P01 k) π1 := by
  have st1 := t4_mesStyle_step (I1 k) (ph k) (mesStyleStart 9) (1 / 2)
    (by simp [mesStyleStart])
    (by rw [supp_ph, cost_ph]; simp [mesStyleStart]; try norm_num)
    ⟨by norm_num, by rw [supp_ph, cost_ph]; simp [mesStyleStart]; try norm_num⟩
  have st2 := t4_mesStyle_step (I1 k) (pg1 k) (t4Next (I1 k) (ph k) (mesStyleStart 9) (1 / 2)) 1
    (by simp [t4Next, mesStyleStart, ph, pg1, Fin.ext_iff])
    (by rw [supp_pg1, cost_pg1]; simp [t4Next, supp_ph, cost_ph, mesStyleStart,
      Finset.sum_insert]; try norm_num)
    ⟨by norm_num, by rw [supp_pg1, cost_pg1]; simp [t4Next, supp_ph, cost_ph, mesStyleStart,
      Finset.sum_insert]; try norm_num⟩
  have st3 := t4_mesStyle_step (I1 k) (pg2 k)
    (t4Next (I1 k) (pg1 k) (t4Next (I1 k) (ph k) (mesStyleStart 9) (1 / 2)) 1) 1
    (by simp [t4Next, mesStyleStart, ph, pg1, pg2, Fin.ext_iff])
    (by rw [supp_pg2, cost_pg2]; simp [t4Next, supp_ph, cost_ph, supp_pg1, cost_pg1,
      mesStyleStart, Finset.sum_insert]; try norm_num)
    ⟨by norm_num, by rw [supp_pg2, cost_pg2]; simp [t4Next, supp_ph, cost_ph, supp_pg1,
      cost_pg1, mesStyleStart, Finset.sum_insert]; try norm_num⟩
  refine ⟨_, MESStyleRun.step _ _ _ _ st1 (MESStyleRun.step _ _ _ _ st2
    (MESStyleRun.step _ _ _ _ st3 (MESStyleRun.refl _))), ?_, ?_⟩
  · simp only [t4Next, mesStyleStart]
    rw [P01_eq]; ext j; simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; tauto
  · funext i
    simp only [t4Next, mesStyleStart, supp_ph, supp_pg1, supp_pg2, cost_ph, cost_pg1, cost_pg2]
    fin_cases i <;> simp [π1] <;> norm_num

theorem profile_I1 (k : ℕ) : IsPreallocationProfile (I1 k) (P01 k) (5 / 9) π1 b1 := by
  refine ⟨by norm_num, ⟨fun i => by unfold π1; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · rw [costSet_P01]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, π1]; norm_num
  · apply t4_rebalanced_of_const (I1 k) (5 / 9) 1 π1 b1
    · intro i; unfold b1; split_ifs <;> norm_num
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, b1]; simp [I1]; norm_num
    · intro i; unfold π1 b1; split_ifs <;> norm_num

theorem terminal_I1 (k : ℕ) : MESTerminal (I1 k) ⟨P01 k, b1⟩ := by
  intro j hj
  have hj3 : 3 ≤ j.val := by simp [P01] at hj; omega
  unfold SupporterFunds
  rw [supp_T1 k j hj3, cost_T1 k j hj3]
  simp [b1]; exact xT_pos k

theorem mes_I1 (k : ℕ) : IsLargeTieMESOutcome (I1 k) (I1 k).cost (P01 k) b1 (P01 k) :=
  ⟨⟨P01 k, b1⟩, LargeTieMESRun.refl _, terminal_I1 k, rfl⟩

theorem not_ejrk_I1 (k : ℕ) : ¬ EJRk (I1 k) (5 / 9) k (P01 k) := by
  intro h
  have hcoh : IsCohesive (I1 k) (5 / 9) {2, 3} (T1 k) := by
    refine ⟨⟨2, by simp⟩, ?_, ?_⟩
    · intro j hj
      simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and, I1_mem]
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp <;> omega
    · rw [costSet_T1]
      have : ({2, 3} : Finset (Fin 9)).card = 2 := by decide
      rw [this]; simp [I1]; norm_num
  rcases h _ _ hcoh with h1 | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · have hint : T1 k ∩ P01 k = ∅ := by
      ext j; simp only [T1, P01, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]; omega
    rw [hint, card_T1] at h1
    simp at h1; omega
  · have hi' : i.val = 2 ∨ i.val = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp
    have hQT : Q ⊆ T1 k := by
      intro j hj
      have := hQ hj
      simp only [Finset.mem_sdiff, I1_mem, P01, Finset.mem_filter, Finset.mem_univ,
        true_and] at this
      simp only [T1, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [costSet_T1, costSet_sub_T1 k Q hQT] at hlt
    have hsat : costSatisfaction (I1 k) i (P01 k) = 1 := by
      unfold costSatisfaction
      have hset : P01 k ∩ (I1 k).approvals i = {⟨i.val - 1, by omega⟩} := by
        ext j; simp only [Finset.mem_inter, P01, Finset.mem_filter, Finset.mem_univ, true_and,
          I1_mem, Finset.mem_singleton, Fin.ext_iff]; omega
      rw [hset, costSet, Finset.sum_singleton, I1_cost, if_neg (by simp; omega),
        if_pos (by simp; omega)]
    rw [hsat] at hlt
    have hk : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
    have hx : (Q.card : ℝ) * xT k ≤ k * xT k := mul_le_mul_of_nonneg_right hk (xT_pos k).le
    have : (k : ℝ) * xT k < 1 / 10 := by
      unfold xT
      rw [show (k : ℝ) * (1 / (10 * ((k : ℝ) + 1))) = k / (10 * (k + 1)) by ring]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

end T4

end MixedPB

open MixedPB in
theorem solution (k : ℕ) :
    (∀ M : AdverseMethod,
      ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_MES α : ℝ)
        (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
        AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
        UsesAdversePayment M I B_MES P₀ π ∧
        IsPreallocationProfile I P₀ α π b ∧
        IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I α k Pstar) ∧
    (k = 1 → ∀ M : AdverseMethod,
      ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
        (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
        0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
        AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
        UsesAdversePayment M I B_MES P₀ π ∧
        IsPreallocationProfile I P₀ α π b ∧
        IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I α k Pstar) ∧
    (∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsMESStylePayment I B_MES P₀ π ∧
      IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I α k Pstar) := by
  have adm2 : AdmissibleRuleInput (T4.I2 k) 5 (T4.P02 k) :=
    ⟨by norm_num, by simp [T4.I2], by rw [T4.costSet_P02]; norm_num⟩
  have beq2 : (5 : ℝ) = costSet (T4.I2 k) (T4.P02 k) + 3 / 5 * (T4.I2 k).budget := by
    rw [T4.costSet_P02]; simp [T4.I2]; norm_num
  have inst1 : ∀ k' : ℕ, ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsMESStylePayment I B_MES P₀ π ∧
      IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I α k' Pstar := by
    intro k'
    refine ⟨9, T4.KT k' + 3, T4.I1 k', 4, 9, 5 / 9, T4.P01 k', T4.P01 k', T4.π1, T4.b1,
      by norm_num, by norm_num, T4.greedy_I1 k', ⟨by norm_num, by simp [T4.I1], by
        rw [T4.costSet_P01]; norm_num⟩, by rw [T4.costSet_P01]; simp [T4.I1]; norm_num,
      T4.mesStyle_I1 k', T4.profile_I1 k', T4.mes_I1 k', T4.not_ejrk_I1 k'⟩
  refine ⟨fun M => ?_, fun hk M => ?_, inst1 k⟩
  · cases M with
    | equalSplit =>
      exact ⟨5, T4.KT k + 2, T4.I2 k, 5, 3 / 5, T4.P02 k, T4.P02 k, T4.π2, T4.b2, adm2, beq2,
        T4.equalSplit_I2 k, T4.profile_I2 k, T4.mes_I2 k, T4.not_ejrk_I2 k⟩
    | mesStyle =>
      exact ⟨5, T4.KT k + 2, T4.I2 k, 5, 3 / 5, T4.P02 k, T4.P02 k, T4.π2, T4.b2, adm2, beq2,
        T4.mesStyle_I2 k, T4.profile_I2 k, T4.mes_I2 k, T4.not_ejrk_I2 k⟩
  · subst hk
    cases M with
    | equalSplit =>
      exact ⟨6, 7, T4.I3, 6, 54, 8 / 9, T4.P03, T4.Pstar3, T4.π3, T4.b3, by norm_num, by norm_num,
        T4.greedy_I3, ⟨by norm_num, by simp [T4.I3_budget], by rw [T4.costSet_P03]; norm_num⟩,
        by rw [T4.costSet_P03, T4.I3_budget]; norm_num,
        T4.equalSplit_I3, T4.profile_I3, T4.mes_I3, T4.not_ejr1_I3⟩
    | mesStyle =>
      obtain ⟨n, m, I, B_G, B_MES, α, P₀, Pstar, π, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        inst1 1
      exact ⟨n, m, I, B_G, B_MES, α, P₀, Pstar, π, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
