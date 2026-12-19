-- Prove2me | solution 1 for MixedPB.equal_split_greedy_first_violates_ejr_k_linear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:08:28.873485+00:00
-- url     : https://prove2.me/submissions/c67899dd-b432-49d2-bd2f-74bf055dd2ad

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace ESLA

/-! Parametric family (`k ≥ 1`), `u = 4k+2`, `s = u²`, `L = 2k(s-1)`.
Voters `Fin (4k+1)`: `0 = j`, outsiders `[1, 2k+1)`, members `[2k+1, 4k+1)`.
Projects `Fin (4k²+k+3)`: `0 = F` (cost `(2k+1)((2k-1)s+1)`, approved by `j` and the outsiders),
`1 = q` (cost `s-(2k+1)`, approved by `j`), `2 = E` (cost `2kL`, approved by the members),
`p_t` (`t ≥ 3`, cost `s`, approved by `j` and the members). -/

def KK (k : ℕ) : ℕ := 4 * k * k + k
def NV (k z : ℕ) : ℕ := 4 * k + 1 + z

variable (k z : ℕ)

def appr (i : Fin (NV k z)) : Finset (Fin (KK k + 3)) :=
  Finset.univ.filter fun p =>
    (i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < 2 * k + 1 ∧ p.val = 0) ∨
      (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ 2 ≤ p.val)

def sv : ℝ := (4 * (k : ℝ) + 2) ^ 2
def rv : ℝ := sv k - (2 * (k : ℝ) + 1)
def Lv : ℝ := 2 * (k : ℝ) * (sv k - 1)
def cFv : ℝ := (2 * (k : ℝ) + 1) * ((2 * (k : ℝ) - 1) * sv k + 1)
def cEv : ℝ := 2 * (k : ℝ) * Lv k

def cst (p : Fin (KK k + 3)) : ℝ :=
  if p.val = 0 then cFv k else if p.val = 1 then rv k else if p.val = 2 then cEv k else sv k

def BG : ℝ := cFv k + rv k

def bud : ℝ := BG k + 2 * (k : ℝ) * rv k + (2 * (k : ℝ) + z) * Lv k

variable {k z}

theorem kge1 (hk : 0 < k) : (1 : ℝ) ≤ k := by exact_mod_cast hk

theorem sv_ge (hk : 0 < k) : 36 ≤ sv k := by
  have := kge1 hk; unfold sv; nlinarith

theorem rv_pos (hk : 0 < k) : 0 < rv k := by
  have := kge1 hk; unfold rv sv; nlinarith

theorem Lv_pos (hk : 0 < k) : 0 < Lv k := by
  have := kge1 hk; have := sv_ge hk; unfold Lv; nlinarith

theorem cFv_pos (hk : 0 < k) : 0 < cFv k := by
  have := kge1 hk; have := sv_ge hk; unfold cFv
  have : 0 < (2 * (k : ℝ) - 1) * sv k + 1 := by nlinarith
  positivity

theorem cEv_pos (hk : 0 < k) : 0 < cEv k := by
  have := kge1 hk; have := Lv_pos hk; unfold cEv; positivity

variable (z) in
def I (hk : 0 < k) : Instance (NV k z) (Fin (KK k + 3)) where
  budget := bud k z
  approvals := appr k z
  cost := cst k
  n_pos := by unfold NV; omega
  budget_pos := by
    have := kge1 hk; have := rv_pos hk; have := Lv_pos hk; have := cFv_pos hk
    unfold bud BG; positivity
  cost_pos := fun p => by
    have := rv_pos hk; have := cFv_pos hk; have := cEv_pos hk; have := sv_ge hk
    unfold cst; split_ifs <;> linarith
  support_nonempty := fun p => by
    by_cases h : p.val = 2
    · exact ⟨⟨2 * k + 1, by unfold NV; omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by unfold NV; omega⟩, by simp [appr]; omega⟩

variable (k z) in
def Jset : Finset (Fin (NV k z)) := Finset.univ.filter fun i => i.val < 1
variable (k z) in
def Mset : Finset (Fin (NV k z)) :=
  Finset.univ.filter fun i => 2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1
variable (k z) in
def Gset : Finset (Fin (NV k z)) := Finset.univ.filter fun i => i.val < 2 * k + 1
variable (k z) in
def Hset : Finset (Fin (NV k z)) :=
  Finset.univ.filter fun i => i.val < 1 ∨ (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1)

variable (k z) in
def j0 : Fin (NV k z) := ⟨0, by unfold NV; omega⟩
variable (k) in
def pF : Fin (KK k + 3) := ⟨0, by omega⟩
variable (k) in
def pq : Fin (KK k + 3) := ⟨1, by omega⟩
variable (k) in
def pE : Fin (KK k + 3) := ⟨2, by omega⟩

variable (k) in
def pre : Finset (Fin (KK k + 3)) := Finset.univ.filter fun p => p.val < 2
variable (k) in
def fin3 : Finset (Fin (KK k + 3)) := Finset.univ.filter fun p => p.val < 3
variable (k) in
def Qset : Finset (Fin (KK k + 3)) := Finset.univ.filter fun p => 3 ≤ p.val ∧ p.val < KK k + 3

variable (hk : 0 < k)

theorem mem_appr (i : Fin (NV k z)) (p : Fin (KK k + 3)) :
    p ∈ (I z hk).approvals i ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < 2 * k + 1 ∧ p.val = 0) ∨
        (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ 2 ≤ p.val)) := by
  simp [I, appr]

theorem mem_supp (p : Fin (KK k + 3)) (i : Fin (NV k z)) :
    i ∈ supporters (I z hk) p ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < 2 * k + 1 ∧ p.val = 0) ∨
        (2 * k + 1 ≤ i.val ∧ i.val < 4 * k + 1 ∧ 2 ≤ p.val)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr hk i p

theorem cost_eq (p : Fin (KK k + 3)) : (I z hk).cost p = cst k p := rfl
theorem budget_eq : (I z hk).budget = bud k z := rfl

theorem card_filter_lt (N a : ℕ) (h : a ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < a)).card = a := by
  have : (Finset.univ.filter (fun j : Fin N => j.val < a)).map Fin.valEmbedding =
      Finset.range a := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

theorem card_filter_ge (N a : ℕ) :
    (Finset.univ.filter (fun j : Fin N => a ≤ j.val)).card = N - a := by
  have : (Finset.univ.filter (fun j : Fin N => a ≤ j.val)).map Fin.valEmbedding =
      Finset.Ico a N := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact ⟨h1, b.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

theorem card_filter_Ico (N a b : ℕ) (h : b ≤ N) :
    (Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have : (Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b)).map Fin.valEmbedding =
      Finset.Ico a b := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨c, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

theorem card_J : (Jset k z).card = 1 := card_filter_lt _ _ (by unfold NV; omega)
theorem card_M : (Mset k z).card = 2 * k := by
  rw [Mset, card_filter_Ico _ _ _ (by unfold NV; omega)]; omega
theorem card_G : (Gset k z).card = 2 * k + 1 := card_filter_lt _ _ (by unfold NV; omega)
theorem card_Q : (Qset k).card = KK k := by
  rw [Qset, card_filter_Ico _ _ _ le_rfl]; omega

theorem supp_F : supporters (I z hk) (pF k) = Gset k z := by
  ext i; rw [mem_supp]; simp only [Gset, pF, Fin.val_mk, and_true, Finset.mem_filter,
    Finset.mem_univ, true_and]; omega
theorem supp_q : supporters (I z hk) (pq k) = Jset k z := by
  ext i; rw [mem_supp]; simp only [Jset, pq, Fin.val_mk, Finset.mem_filter, Finset.mem_univ,
    true_and]; omega
theorem supp_E : supporters (I z hk) (pE k) = Mset k z := by
  ext i; rw [mem_supp]; simp only [Mset, pE, Fin.val_mk, Finset.mem_filter, Finset.mem_univ,
    true_and]; omega
theorem supp_p (p : Fin (KK k + 3)) (hp : 3 ≤ p.val) : supporters (I z hk) p = Hset k z := by
  ext i; rw [mem_supp]; simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem H_eq : Hset k z = insert (j0 k z) (Mset k z) := by
  ext i; simp only [Hset, Mset, j0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.ext_iff]; omega
theorem j0_notin : j0 k z ∉ Mset k z := by
  simp only [Mset, j0, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem card_H : (Hset k z).card = 2 * k + 1 := by
  rw [H_eq, Finset.card_insert_of_notMem j0_notin, card_M]

theorem supp_card_le (p : Fin (KK k + 3)) : (supporters (I z hk) p).card ≤ 2 * k + 1 := by
  by_cases h0 : p.val = 0
  · have : p = pF k := Fin.ext h0
    rw [this, supp_F, card_G]
  by_cases h1 : p.val = 1
  · have : p = pq k := Fin.ext h1
    rw [this, supp_q, card_J]; omega
  by_cases h2 : p.val = 2
  · have : p = pE k := Fin.ext h2
    rw [this, supp_E, card_M]; omega
  rw [supp_p hk p (by omega), card_H]

theorem cF : (I z hk).cost (pF k) = cFv k := by simp [cost_eq, cst, pF]
theorem cq : (I z hk).cost (pq k) = rv k := by simp [cost_eq, cst, pq]
theorem cE : (I z hk).cost (pE k) = cEv k := by simp [cost_eq, cst, pE]
theorem cP (p : Fin (KK k + 3)) (hp : 3 ≤ p.val) : (I z hk).cost p = sv k := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem pre_eq : pre k = {pF k, pq k} := by
  ext p; simp only [pre, pF, pq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.ext_iff]; omega
theorem pF_ne_pq : pF k ≠ pq k := by simp [pF, pq, Fin.ext_iff]

theorem costSet_pre : costSet (I z hk) (pre k) = BG k := by
  rw [pre_eq, costSet, Finset.sum_pair pF_ne_pq, cF, cq, BG]

/-! ### Greedy (standard): `F` (tied with the `p_t` at support `2k+1`), then `q`. -/

theorem afford_F (q : Fin (KK k + 3)) (hq : AffordableAt (I z hk) (BG k) {pF k} q) :
    q = pq k := by
  have hk1 := kge1 hk
  have hs := sv_ge hk
  obtain ⟨hq1, hq2⟩ := hq
  rw [costSet, Finset.sum_singleton, cF, BG] at hq2
  have hc : (I z hk).cost q ≤ rv k := by linarith
  apply Fin.ext
  show q.val = 1
  by_contra hne
  have hq0 : q.val ≠ 0 := fun h => hq1 (by simp [pF, Fin.ext_iff, h])
  by_cases h2 : q.val = 2
  · have : q = pE k := Fin.ext h2
    rw [this, cE, cEv, Lv, rv] at hc
    have hk2 : (1 : ℝ) ≤ (k : ℝ) * k := by nlinarith
    have h3 : 4 * (sv k - 1) ≤ 4 * ((k : ℝ) * k) * (sv k - 1) := by
      have := mul_le_mul_of_nonneg_right hk2 (show (0 : ℝ) ≤ sv k - 1 by linarith)
      linarith
    nlinarith
  · rw [cP hk q (by omega), rv] at hc
    linarith

theorem greedy : IsGreedyOutcome (I z hk) .standard (BG k) ∅ (pre k) := by
  have hr := rv_pos hk
  refine GreedyRun.step_standard _ _ (pF k) rfl
    ⟨⟨Finset.notMem_empty _, by simp [costSet, cF, BG]; linarith⟩,
      fun q _ => by rw [supp_F, card_G]; exact supp_card_le hk q⟩ ?_
  have hS : insert (pF k) (∅ : Finset (Fin (KK k + 3))) = {pF k} := by simp
  rw [hS]
  refine GreedyRun.step_standard _ _ (pq k) rfl
    ⟨⟨by simp [pF_ne_pq.symm], by simp [costSet, cF, cq, BG]⟩,
      fun q hq => by rw [afford_F hk q hq]⟩ ?_
  have h1 : insert (pq k) {pF k} = pre k := by
    rw [pre_eq]; ext p; simp; tauto
  rw [h1]
  apply GreedyRun.stop
  intro p _
  rw [costSet_pre]
  have := (I z hk).cost_pos p
  linarith

/-! ### Equal-Split payments and rebalancing: all endowments equal `L`. -/

theorem sum_three (N a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ N) (x y z : ℝ) :
    ∑ i : Fin N, (if i.val < 1 then x else if i.val < a then y else z) =
      x + ((a : ℝ) - 1) * y + ((N : ℝ) - a) * z := by
  have hf := Fin.sum_univ_eq_sum_range (fun m => if m < 1 then x else if m < a then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by omega)
    (show 1 ≤ N by omega), ← Finset.sum_Ico_consecutive _ h1 h2]
  have e1 : ∑ m ∈ Finset.Ico 0 1, (if m < 1 then x else if m < a then y else z) = x := by simp
  have e2 : ∑ m ∈ Finset.Ico 1 a, (if m < 1 then x else if m < a then y else z) =
      ((a : ℝ) - 1) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]; simp
  have e3 : ∑ m ∈ Finset.Ico a N, (if m < 1 then x else if m < a then y else z) =
      ((N : ℝ) - a) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2]
  rw [e1, e2, e3]; ring

variable (k z) in
def πv (i : Fin (NV k z)) : ℝ :=
  if i.val < 1 then Lv k else if i.val < 2 * k + 1 then (2 * (k : ℝ) - 1) * sv k + 1 else 0

theorem es_val : equalSplitPayment (I z hk) (pre k) = πv k z := by
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < 1
  · have : pre k ∩ (I z hk).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, if_pos h1, pre_eq, Finset.sum_pair pF_ne_pq, supp_F, card_G, supp_q, card_J, cF, cq,
      Lv, cFv, rv]
    push_cast; field_simp
    ring
  by_cases h2 : i.val < 2 * k + 1
  · have : pre k ∩ (I z hk).approvals i = {pF k} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pF, Fin.ext_iff]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_singleton, supp_F, card_G, cF, cFv]
    push_cast; field_simp
  · have : pre k ∩ (I z hk).approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_empty]

variable (k z) in
def bv (i : Fin (NV k z)) : ℝ :=
  if i.val < 1 then 0 else if i.val < 2 * k + 1 then rv k else Lv k

variable (k z) in
def αA : ℝ := (2 * (k : ℝ) * rv k + (2 * (k : ℝ) + z) * Lv k) / bud k z

variable (k z) in
def αE : ℝ := Lv k * ((NV k z : ℕ) : ℝ) / bud k z

theorem bud_pos (hk : 0 < k) : 0 < bud k z := (I z hk).budget_pos

theorem NV_cast : ((NV k z : ℕ) : ℝ) = 4 * (k : ℝ) + 1 + z := by unfold NV; push_cast; ring

theorem sum_bv : ∑ i, bv k z i = 2 * (k : ℝ) * rv k + (2 * (k : ℝ) + z) * Lv k := by
  unfold bv
  rw [sum_three (NV k z) (2 * k + 1) (by omega) (by unfold NV; omega), NV_cast]
  push_cast; ring

theorem sum_πv : ∑ i, πv k z i = BG k := by
  unfold πv
  rw [sum_three (NV k z) (2 * k + 1) (by omega) (by unfold NV; omega), NV_cast]
  unfold BG Lv cFv rv; push_cast; ring

theorem rebalanced_of_const {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (J : Instance n P) (α L : ℝ) (π b : Fin n → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * J.budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced J α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨⟨0, J.n_pos⟩, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have hn : (0 : ℝ) < n := by exact_mod_cast J.n_pos
  have h1 : ∑ _i : Fin n, L' ≤ ∑ i : Fin n, (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin n, (π i + b' i) = ∑ i : Fin n, (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 hn

theorem endow (i : Fin (NV k z)) : equalSplitPayment (I z hk) (pre k) i + bv k z i = Lv k := by
  rw [es_val]; unfold πv bv Lv rv; split_ifs <;> ring

theorem profile : IsPreallocationProfile (I z hk) (pre k) (αA k z)
    (equalSplitPayment (I z hk) (pre k)) (bv k z) := by
  have hk1 := kge1 hk
  have hr := rv_pos hk
  have hL := Lv_pos hk
  have hs := sv_ge hk
  refine ⟨by unfold αA; have := bud_pos (z := z) hk; positivity, ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [es_val]; unfold πv; split_ifs
    · linarith
    · nlinarith
    · exact le_rfl
  · rw [es_val, sum_πv, costSet_pre]
  · apply rebalanced_of_const (I z hk) (αA k z) (Lv k)
    · intro i; unfold bv; split_ifs <;> linarith
    · rw [sum_bv, αA, budget_eq, div_mul_cancel₀ _ (bud_pos hk).ne']
    · exact endow hk

theorem minshare : IsMinimumVoterBudgetShare (I z hk) (equalSplitPayment (I z hk) (pre k)) (bv k z)
    (αE k z) :=
  ⟨Lv k, ⟨fun i => (endow hk i).ge, ⟨j0 k z, endow hk _⟩⟩, by rw [αE, budget_eq]⟩

/-! ### MES: buys `E` at rate `1/(2k)` (tied with the `p_t`), exhausting the members. -/

theorem bv_M (i : Fin (NV k z)) (hi : i ∈ Mset k z) : bv k z i = Lv k := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_neg (by omega)]

theorem bv_j0 : bv k z (j0 k z) = 0 := by simp [bv, j0]

variable (k z) in
def s0 : MESState (NV k z) (Fin (KK k + 3)) := ⟨pre k, bv k z⟩

variable (k z) in
def r1 (i : Fin (NV k z)) : ℝ :=
  if i.val < 1 then 0 else if i.val < 2 * k + 1 then rv k else if i.val < 4 * k + 1 then 0 else Lv k

variable (k z) in
def s1 : MESState (NV k z) (Fin (KK k + 3)) := ⟨fin3 k, r1 k z⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset k z, c = (2 * (k : ℝ)) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]; push_cast; ring

theorem rho_cE (hk : 0 < k) : 1 / (2 * (k : ℝ)) * cEv k = Lv k := by
  have := kge1 hk
  unfold cEv; field_simp

theorem rate_E : MESRate (I z hk) (I z hk).cost (s0 k z) (pE k) (1 / (2 * (k : ℝ))) := by
  have := kge1 hk
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => Lv k) (fun i hi => by
    rw [bv_M i hi, cE, rho_cE hk, min_self]), sum_M_const, cE, cEv]

theorem rate_E_ge (σ : ℝ) (h : MESRate (I z hk) (I z hk).cost (s0 k z) (pE k) σ) :
    1 / (2 * (k : ℝ)) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset k z, min ((s0 k z).remaining i) (σ * (I z hk).cost (pE k)) ≤
      ∑ _i ∈ Mset k z, σ * (I z hk).cost (pE k) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const] at hle
  have hc := (I z hk).cost_pos (pE k)
  have hk1 : (0 : ℝ) < 2 * k := by have := kge1 hk; linarith
  rw [div_le_iff₀ hk1]
  have : (I z hk).cost (pE k) * 1 ≤ (I z hk).cost (pE k) * (σ * (2 * (k : ℝ))) := by nlinarith
  have := le_of_mul_le_mul_left this hc
  linarith

theorem rate_p_ge (p : Fin (KK k + 3)) (hp : 3 ≤ p.val) (σ : ℝ)
    (h : MESRate (I z hk) (I z hk).cost (s0 k z) p σ) : 1 / (2 * (k : ℝ)) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p hk p hp, H_eq, Finset.sum_insert j0_notin, cP hk p hp] at hsum
  have h0 : min ((s0 k z).remaining (j0 k z)) (σ * sv k) ≤ 0 := by
    simp only [s0]; rw [bv_j0]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k z, min ((s0 k z).remaining i) (σ * sv k) ≤
      ∑ _i ∈ Mset k z, σ * sv k := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hs : 0 < sv k := by have := sv_ge hk; linarith
  have hk1 : (0 : ℝ) < 2 * k := by have := kge1 hk; linarith
  rw [div_le_iff₀ hk1]
  have h5 : sv k * 1 ≤ sv k * (σ * (2 * (k : ℝ))) := by nlinarith
  have := le_of_mul_le_mul_left h5 hs
  linarith

theorem funds_E : SupporterFunds (I z hk) (s0 k z) (pE k) = cEv k := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => Lv k) (fun i hi => bv_M i hi), sum_M_const, cEv]

theorem select1 : MESSelects (I z hk) (I z hk).cost (s0 k z) (pE k) (1 / (2 * (k : ℝ))) := by
  refine ⟨⟨by simp [s0, pre, pE], by rw [funds_E, cE]⟩, ⟨rate_E hk, fun σ h => rate_E_ge hk σ h⟩,
    fun q σ hq hσ => ?_⟩
  have hq1 := hq.1
  simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
  by_cases h2 : q.val = 2
  · have : q = pE k := Fin.ext h2
    subst this
    exact rate_E_ge hk σ hσ.1
  · exact rate_p_ge hk q (by omega) σ hσ.1

theorem next1 : s1 k z = mesNext (I z hk) (I z hk).cost (s0 k z) (pE k) (1 / (2 * (k : ℝ))) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext p
    simp only [fin3, pre, pE, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff]
    omega
  · funext i
    rw [supp_E]
    by_cases hi : i ∈ Mset k z
    · rw [if_pos hi, bv_M i hi, cE, rho_cE hk, min_self, sub_self]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1; rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]
    · rw [if_neg hi]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1 bv
      split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I z hk) (s1 k z) := by
  intro p hp
  simp only [s1, fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
  unfold SupporterFunds
  rw [supp_p hk p (by omega), cP hk p (by omega)]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; split_ifs <;> first | rfl | omega)]
  have := sv_ge hk
  linarith

theorem mes : IsCostMESOutcome (I z hk) (pre k) (bv k z) (fin3 k) :=
  ⟨s1 k z, MESRun.step (s0 k z) (s1 k z) (s1 k z) (pE k) _ (select1 hk) (next1 hk) (MESRun.refl _),
    terminal hk, rfl⟩

/-! ### The violation: `N' = {j} ∪ members`, `T = {p_t}`. -/

theorem KK_cast : ((KK k : ℕ) : ℝ) = 4 * (k : ℝ) ^ 2 + (k : ℝ) := by
  unfold KK; push_cast; ring

theorem costQ : costSet (I z hk) (Qset k) = (4 * (k : ℝ) ^ 2 + (k : ℝ)) * sv k := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => sv k) (fun p hp => by
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact cP hk p hp.1), Finset.sum_const, card_Q, nsmul_eq_mul, KK_cast]

theorem hQ : Qset k ⊆ commonApproved (I z hk) (Hset k z) := by
  intro p hp
  simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [commonApproved, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [mem_appr]; omega

theorem cohesive (θ : ℝ) (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) ≤ θ) :
    IsCohesive (I z hk) (θ * αE k z) (Hset k z) (Qset k) := by
  have hk1 := kge1 hk
  refine ⟨⟨j0 k z, by simp [Hset, j0]⟩, hQ hk, ?_⟩
  have hthr : θ * αE k z * ((Hset k z).card : ℝ) * (I z hk).budget / ((NV k z : ℕ) : ℝ) =
      θ * ((2 * (k : ℝ) + 1) * Lv k) := by
    rw [card_H, budget_eq, αE, NV_cast]
    have := bud_pos (z := z) hk
    push_cast
    field_simp
  rw [hthr, costQ]
  have h1 : (4 * (k : ℝ) ^ 2 + (k : ℝ)) * sv k =
      (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 1) * Lv k) := by
    unfold Lv sv; field_simp; ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right hθ (by have := Lv_pos hk; positivity)

theorem sat_H (i : Fin (NV k z)) (hi : i ∈ Hset k z) :
    costSatisfaction (I z hk) i (fin3 k) ≤ 4 * (k : ℝ) ^ 2 * sv k := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < 1
  · have : fin3 k ∩ (I z hk).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, fin3, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, costSet_pre, BG, cFv, rv]; nlinarith
  · have : fin3 k ∩ (I z hk).approvals i = {pE k} := by
      ext p; simp only [Finset.mem_inter, fin3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pE, Fin.ext_iff]
      rw [mem_appr]; omega
    rw [this, costSet, Finset.sum_singleton, cE, cEv, Lv]
    have := kge1 hk
    nlinarith

theorem not_ejrk (θ : ℝ) (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) ≤ θ) :
    ¬ EJRk (I z hk) (θ * αE k z) k (fin3 k) := by
  intro h
  rcases h _ _ (cohesive hk θ hθ) with h1 | ⟨i, hi, Q, hQs, hQk, hlt⟩
  · have hint : Qset k ∩ fin3 k = ∅ := by
      ext p; simp only [Qset, fin3, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]; omega
    rw [hint, card_Q] at h1
    simp only [Finset.card_empty, Nat.cast_zero] at h1
    have : k ≤ KK k := by unfold KK; omega
    omega
  · have hQc : costSet (I z hk) Q ≤ (k : ℝ) * sv k := by
      have hle : ∀ a ∈ Q, (I z hk).cost a = sv k := by
        intro a ha
        have := hQs ha
        rw [Finset.mem_sdiff] at this
        have h3 : 3 ≤ a.val := by
          have := this.2
          simp only [fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact cP hk a h3
      unfold costSet
      rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
      have : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
      have := sv_ge hk
      nlinarith
    rw [costQ] at hlt
    have := sat_H hk i hi
    nlinarith


/-! ### Available-share version with large-project tie-breaking. -/

theorem αA_mul : αA k z * (I z hk).budget = 2 * (k : ℝ) * rv k + (2 * (k : ℝ) + z) * Lv k := by
  rw [αA, budget_eq, div_mul_cancel₀ _ (bud_pos (z := z) hk).ne']

theorem cohesiveA (θ : ℝ) (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) < θ)
    (hz : 4 * (k : ℝ) + 1 ≤ (z : ℝ) * (θ - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3))) :
    IsCohesive (I z hk) (θ * αA k z) (Hset k z) (Qset k) := by
  have hk1 := kge1 hk
  have hr := rv_pos hk
  have hL := Lv_pos hk
  have hθ0lt : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hθ0pos : 0 < (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) := by positivity
  refine ⟨⟨j0 k z, by simp [Hset, j0]⟩, hQ hk, ?_⟩
  have hthr : θ * αA k z * ((Hset k z).card : ℝ) * (I z hk).budget / ((NV k z : ℕ) : ℝ) =
      θ * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) * rv k + (2 * (k : ℝ) + z) * Lv k) /
        (4 * (k : ℝ) + 1 + z) := by
    rw [card_H, mul_assoc (θ * αA k z), mul_comm (((2 * k + 1 : ℕ) : ℝ)), ← mul_assoc,
      mul_assoc θ, αA_mul, NV_cast]
    push_cast; ring
  rw [hthr, costQ]
  have h1 : (4 * (k : ℝ) ^ 2 + (k : ℝ)) * sv k =
      (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) * ((2 * (k : ℝ) + 1) * Lv k) := by
    unfold Lv sv; field_simp; ring
  rw [h1, le_div_iff₀ (by positivity)]
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have h2 : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1) ≤ 4 * (k : ℝ) + 1 := by
    nlinarith
  have key : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) * (4 * (k : ℝ) + 1 + z) ≤
      θ * (2 * (k : ℝ) + z) := by nlinarith
  have hg : 0 < (2 * (k : ℝ) + 1) * Lv k := by positivity
  have h3 := mul_le_mul_of_nonneg_left key hg.le
  have h4 : 0 ≤ θ * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) * rv k) := by
    have : 0 < θ := by linarith
    positivity
  nlinarith

theorem not_ejrkA (θ : ℝ) (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) < θ)
    (hz : 4 * (k : ℝ) + 1 ≤ (z : ℝ) * (θ - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3))) :
    ¬ EJRk (I z hk) (θ * αA k z) k (fin3 k) := by
  intro h
  rcases h _ _ (cohesiveA hk θ hθ hz) with h1 | ⟨i, hi, Q, hQs, hQk, hlt⟩
  · have hint : Qset k ∩ fin3 k = ∅ := by
      ext p; simp only [Qset, fin3, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false]; omega
    rw [hint, card_Q] at h1
    simp only [Finset.card_empty, Nat.cast_zero] at h1
    have : k ≤ KK k := by unfold KK; omega
    omega
  · have hQc : costSet (I z hk) Q ≤ (k : ℝ) * sv k := by
      have hle : ∀ a ∈ Q, (I z hk).cost a = sv k := by
        intro a ha
        have := hQs ha
        rw [Finset.mem_sdiff] at this
        have h3 : 3 ≤ a.val := by
          have := this.2
          simp only [fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact this
        exact cP hk a h3
      unfold costSet
      rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
      have : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
      have := sv_ge hk
      nlinarith
    rw [costQ] at hlt
    have := sat_H hk i hi
    nlinarith

theorem greedyL : IsLargeTieGreedyOutcome (I z hk) (BG k) ∅ (pre k) := by
  have hr := rv_pos hk
  have hk1 := kge1 hk
  have hs := sv_ge hk
  have hFaff : AffordableAt (I z hk) (BG k) ∅ (pF k) :=
    ⟨Finset.notMem_empty _, by simp [costSet, cF, BG]; linarith⟩
  refine LargeTieGreedyRun.step _ _ (pF k)
    ⟨⟨hFaff, fun q _ => by rw [supp_F, card_G]; exact supp_card_le hk q⟩, fun q hq => ?_⟩ ?_
  · have hcard := hq.2 (pF k) hFaff
    rw [supp_F, card_G] at hcard
    by_cases h0 : q.val = 0
    · have : q = pF k := Fin.ext h0
      rw [this]
    by_cases h1 : q.val = 1
    · have : q = pq k := Fin.ext h1
      rw [this, supp_q, card_J] at hcard; omega
    by_cases h2 : q.val = 2
    · have : q = pE k := Fin.ext h2
      rw [this, supp_E, card_M] at hcard; omega
    rw [cP hk q (by omega), cF, cFv]
    have h3 : (1 : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
    have h4 : sv k ≤ (2 * (k : ℝ) - 1) * sv k := by nlinarith
    nlinarith
  have hS : insert (pF k) (∅ : Finset (Fin (KK k + 3))) = {pF k} := by simp
  have hqaff : AffordableAt (I z hk) (BG k) {pF k} (pq k) :=
    ⟨by simp [pF_ne_pq.symm], by simp [costSet, cF, cq, BG]⟩
  rw [hS]
  refine LargeTieGreedyRun.step _ _ (pq k)
    ⟨⟨hqaff, fun q hq => by rw [afford_F hk q hq]⟩, fun q hq => by rw [afford_F hk q hq.1]⟩ ?_
  have h1 : insert (pq k) {pF k} = pre k := by
    rw [pre_eq]; ext p; simp; tauto
  rw [h1]
  apply LargeTieGreedyRun.stop
  intro p _
  rw [costSet_pre]
  have := (I z hk).cost_pos p
  linarith

theorem select1L :
    MESSelectsLarge (I z hk) (I z hk).cost (s0 k z) (pE k) (1 / (2 * (k : ℝ))) := by
  refine ⟨select1 hk, fun q σ hq _ _ => ?_⟩
  have hq1 := hq.1
  simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
  by_cases h2 : q.val = 2
  · have : q = pE k := Fin.ext h2
    rw [this]
  · rw [cP hk q (by omega), cE, cEv, Lv]
    have hk1 := kge1 hk
    have hs := sv_ge hk
    have hk2 : (1 : ℝ) ≤ (k : ℝ) * k := by nlinarith
    have h3 : 4 * (sv k - 1) ≤ 4 * ((k : ℝ) * k) * (sv k - 1) := by
      have := mul_le_mul_of_nonneg_right hk2 (show (0 : ℝ) ≤ sv k - 1 by linarith)
      linarith
    nlinarith

theorem mesL : IsLargeTieMESOutcome (I z hk) (I z hk).cost (pre k) (bv k z) (fin3 k) :=
  ⟨s1 k z, LargeTieMESRun.step (s0 k z) (s1 k z) (s1 k z) (pE k) _ (select1L hk) (next1 hk)
    (LargeTieMESRun.refl _), terminal hk, rfl⟩

end ESLA

end MixedPB

open MixedPB in
theorem solution (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) < θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I (θ * α) k Pstar := by
  have hk0 : 0 < k := hk
  have hpos : 0 < θ - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ,
      4 * (k : ℝ) + 1 ≤ (z : ℝ) * (θ - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3)) := by
    refine ⟨⌈(4 * (k : ℝ) + 1) / (θ - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3))⌉₊, ?_⟩
    have := Nat.le_ceil ((4 * (k : ℝ) + 1) / (θ - (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3)))
    rwa [div_le_iff₀ hpos] at this
  have hr := ESLA.rv_pos hk0
  have hL := ESLA.Lv_pos hk0
  have hkR := ESLA.kge1 hk0
  have hBG : 0 < ESLA.BG k := by
    have := ESLA.cFv_pos hk0; unfold ESLA.BG; linarith
  have hBGle : ESLA.BG k ≤ ESLA.bud k z := by
    unfold ESLA.bud
    have : 0 ≤ 2 * (k : ℝ) * ESLA.rv k + (2 * (k : ℝ) + z) * ESLA.Lv k := by positivity
    linarith
  refine ⟨ESLA.NV k z, ESLA.KK k + 3, ESLA.I z hk0, ESLA.BG k, ESLA.bud k z, ESLA.αA k z,
    ESLA.pre k, ESLA.fin3 k, equalSplitPayment (ESLA.I z hk0) (ESLA.pre k), ESLA.bv k z, hBG,
    hBGle, ESLA.greedyL hk0, ⟨ESLA.bud_pos hk0, le_rfl, by rw [ESLA.costSet_pre]; exact hBGle⟩,
    ?_, rfl, ESLA.profile hk0, ESLA.mesL hk0, ESLA.not_ejrkA hk0 θ hθ hz⟩
  rw [ESLA.costSet_pre, ESLA.αA_mul]
  unfold ESLA.bud; ring
