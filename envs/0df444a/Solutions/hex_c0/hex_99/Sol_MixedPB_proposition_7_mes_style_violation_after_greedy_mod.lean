-- Prove2me | solution 1 for MixedPB.proposition_7_mes_style_violation_after_greedy_mod
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:04:19.50923+00:00
-- url     : https://prove2.me/submissions/54801f7f-43f2-4d31-8bee-627f4862bc0b

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_8c.hex_2f.Def_MixedPB_Prop7Data

set_option autoImplicit false

noncomputable section

namespace MixedPB

/-! Generic MES facts under cost utility. -/
namespace MESGen7

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem rate_lb (I : Instance n P) (s : MESState n P) (q : P) (σ : ℝ)
    (h : MESRate I I.cost s q σ) : 1 / ((supporters I q).card : ℝ) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  have hc := I.cost_pos q
  have hN : (0 : ℝ) < (supporters I q).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty q)
  have : I.cost q ≤ (supporters I q).card * (σ * I.cost q) := by
    calc I.cost q = ∑ i ∈ supporters I q, min (s.remaining i) (σ * I.cost q) := hsum.symm
      _ ≤ ∑ i ∈ supporters I q, σ * I.cost q := Finset.sum_le_sum fun i _ => min_le_right _ _
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ hN]
  nlinarith

theorem least_equal (I : Instance n P) (s : MESState n P) (p : P)
    (h : ∀ i ∈ supporters I p, I.cost p / (supporters I p).card ≤ s.remaining i) :
    IsLeastMESRate I I.cost s p (1 / (supporters I p).card) := by
  have hN : (0 : ℝ) < (supporters I p).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
  refine ⟨⟨by positivity, ?_⟩, fun q hq => rate_lb I s p q hq⟩
  have hm : ∀ i ∈ supporters I p, min (s.remaining i) (1 / ((supporters I p).card : ℝ) * I.cost p)
      = I.cost p / (supporters I p).card := fun i hi => by
    rw [show 1 / ((supporters I p).card : ℝ) * I.cost p = I.cost p / (supporters I p).card by ring]
    exact min_eq_right (h i hi)
  rw [Finset.sum_congr rfl hm, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem funds_ge (I : Instance n P) (s : MESState n P) (p : P)
    (h : ∀ i ∈ supporters I p, I.cost p / (supporters I p).card ≤ s.remaining i) :
    I.cost p ≤ SupporterFunds I s p := by
  have hN : (0 : ℝ) < (supporters I p).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
  calc I.cost p = ∑ _i ∈ supporters I p, I.cost p / (supporters I p).card := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    _ ≤ _ := Finset.sum_le_sum h

theorem selects_equal (I : Instance n P) (s : MESState n P) (p : P) (hp : p ∉ s.chosen)
    (h : ∀ i ∈ supporters I p, I.cost p / (supporters I p).card ≤ s.remaining i)
    (hmax : ∀ q, MESPurchasable I s q → (supporters I q).card ≤ (supporters I p).card) :
    MESSelects I I.cost s p (1 / (supporters I p).card) := by
  refine ⟨⟨hp, funds_ge I s p h⟩, least_equal I s p h, fun q σ hq hσ => ?_⟩
  have h1 := rate_lb I s q σ hσ.1
  have hq0 : (0 : ℝ) < (supporters I q).card := by exact_mod_cast Finset.card_pos.2 (I.support_nonempty q)
  have h2 : ((supporters I q).card : ℝ) ≤ (supporters I p).card := by exact_mod_cast hmax q hq
  calc 1 / ((supporters I p).card : ℝ) ≤ 1 / (supporters I q).card :=
        one_div_le_one_div_of_le hq0 h2
    _ ≤ σ := h1

theorem next_rem_supp (I : Instance n P) (s : MESState n P) (p : P) (i : Fin n)
    (hi : i ∈ supporters I p) (h : I.cost p / (supporters I p).card ≤ s.remaining i) :
    (mesNext I I.cost s p (1 / (supporters I p).card)).remaining i
      = s.remaining i - I.cost p / (supporters I p).card := by
  simp only [mesNext, if_pos hi]
  rw [min_eq_right (by rw [one_div_mul_eq_div]; exact h), one_div_mul_eq_div]

theorem next_rem_not (I : Instance n P) (s : MESState n P) (p : P) (ρ : ℝ) (i : Fin n)
    (hi : i ∉ supporters I p) : (mesNext I I.cost s p ρ).remaining i = s.remaining i := by
  simp only [mesNext, if_neg hi]

theorem mem_common_of (I : Instance n P) (N' : Finset (Fin n)) (p : P)
    (h : ∀ i ∈ N', p ∈ I.approvals i) : p ∈ commonApproved I N' := by
  unfold commonApproved; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩

theorem subset_common_of (I : Instance n P) (N' : Finset (Fin n)) (T : Finset P)
    (h : ∀ p ∈ T, ∀ i ∈ N', p ∈ I.approvals i) : T ⊆ commonApproved I N' :=
  fun p hp => mem_common_of I N' p (h p hp)

theorem mem_sdiff' (A C : Finset P) (q : P) (hq : q ∈ A \ C) : q ∈ A ∧ q ∉ C :=
  Finset.mem_sdiff.1 hq

theorem costSet_le_card_mul (I : Instance n P) (Q S : Finset P) (c : ℝ) (hQ : Q ⊆ S)
    (h : ∀ q ∈ S, I.cost q ≤ c) : costSet I Q ≤ Q.card * c := by
  unfold costSet
  calc ∑ q ∈ Q, I.cost q ≤ ∑ _q ∈ Q, c := Finset.sum_le_sum fun q hq => h q (hQ hq)
    _ = Q.card * c := by rw [Finset.sum_const, nsmul_eq_mul]

theorem ejrk_fail (I : Instance n P) (α : ℝ) (k : ℕ) (Pstar N' : Finset P) (N : Finset (Fin n))
    (hcoh : IsCohesive I α N N')
    (h1 : ¬ ((N'.card : ℤ) - k < ((N' ∩ Pstar).card : ℤ)))
    (h2 : ∀ i ∈ N, ∀ Q : Finset P, Q ⊆ I.approvals i \ Pstar → Q.card ≤ k →
      costSatisfaction I i Pstar + costSet I Q ≤ costSet I N') : ¬ EJRk I α k Pstar := by
  intro h
  rcases h N N' hcoh with h | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · exact h1 h
  · have := h2 i hi Q hQ hQk; linarith

theorem sdiff_mem (Q A C : Finset P) (hQ : Q ⊆ A \ C) (p : P) (hp : p ∈ Q) : p ∈ A ∧ p ∉ C :=
  Finset.mem_sdiff.1 (hQ hp)

end MESGen7

namespace MSProp7

attribute [local instance] Classical.propDecidable
attribute [local irreducible] MixedPB.prop7Approvals MixedPB.instFintypeProp7Project

variable {k : ℕ}

def lift (j : Fin 50) : Fin 100 := ⟨j.val, by omega⟩

def liftEmb : Fin 50 ↪ Fin 100 := ⟨lift, fun a b h => by
  simp only [lift, Fin.mk.injEq] at h; exact Fin.ext h⟩

theorem app1 (i : Fin 100) (j : Fin 50) :
    Prop7Project.type1 j ∈ prop7Approvals k i ↔ (i.val = j.val ∨ 61 ≤ i.val) := by
  unfold prop7Approvals; rw [Finset.mem_filter]; simp
theorem app2 (i : Fin 100) (S : TenSet) (x : Fin (5 * prop7Lambda k)) :
    Prop7Project.type2 S x ∈ prop7Approvals k i ↔ ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S.1 := by
  unfold prop7Approvals; rw [Finset.mem_filter]; simp
theorem app3 (i : Fin 100) (S : FortySet) (x : Fin (40 * prop7Lambda k)) :
    Prop7Project.type3 S x ∈ prop7Approvals k i ↔ ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S.1 := by
  unfold prop7Approvals; rw [Finset.mem_filter]; simp
theorem app4 (i : Fin 100) :
    (Prop7Project.type4 : Prop7Project k) ∈ prop7Approvals k i ↔ (50 ≤ i.val ∧ i.val ≤ 60) := by
  unfold prop7Approvals; rw [Finset.mem_filter]; simp

theorem lam_pos (hk : 0 < k) : 0 < prop7Lambda k := by unfold prop7Lambda; omega
theorem lam_ge (hk : 0 < k) : k ≤ 4 * prop7Lambda k := by unfold prop7Lambda; omega

def H : Finset (Fin 100) := Finset.univ.filter fun i => 61 ≤ i.val
def W : Finset (Fin 100) := Finset.univ.filter fun i => 50 ≤ i.val ∧ i.val ≤ 60

theorem card_H : H.card = 39 := by decide
theorem card_W : W.card = 11 := by decide

/-- Support sets. -/
def V : Prop7Project k → Finset (Fin 100)
  | .type1 j => insert (lift j) H
  | .type2 S _ => S.1.map liftEmb
  | .type3 S _ => S.1.map liftEmb
  | .type4 => W

def sz : Prop7Project k → ℕ
  | .type1 _ => 40
  | .type2 _ _ => 10
  | .type3 _ _ => 40
  | .type4 => 11

theorem mem_map_lift (S : Finset (Fin 50)) (i : Fin 100) :
    i ∈ S.map liftEmb ↔ ∃ h : i.val < 50, (⟨i.val, h⟩ : Fin 50) ∈ S := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
  · rintro ⟨h, hm⟩; exact ⟨_, hm, Fin.ext rfl⟩

theorem mem_V (p : Prop7Project k) (i : Fin 100) : i ∈ V p ↔ p ∈ prop7Approvals k i := by
  cases p with
  | type1 j =>
    rw [app1]; simp only [V, Finset.mem_insert, H, Finset.mem_filter, Finset.mem_univ, true_and,
      lift, Fin.ext_iff]
  | type2 S x => rw [app2]; exact mem_map_lift _ _
  | type3 S x => rw [app3]; exact mem_map_lift _ _
  | type4 => rw [app4]; simp [V, W]

theorem card_V (p : Prop7Project k) : (V p).card = sz p := by
  cases p with
  | type1 j =>
    simp only [V, sz]
    rw [Finset.card_insert_of_notMem, card_H]
    simp [H, lift]; omega
  | type2 S x => simp only [V, sz]; rw [Finset.card_map]; exact S.2
  | type3 S x => simp only [V, sz]; rw [Finset.card_map]; exact S.2
  | type4 => exact card_W

theorem cost_pos (hk : 0 < k) (p : Prop7Project k) : 0 < prop7Cost k p := by
  have : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  cases p <;> simp only [prop7Cost] <;> positivity

def I7 (hk : 0 < k) : Instance 100 (Prop7Project k) where
  budget := 100
  approvals := prop7Approvals k
  cost := prop7Cost k
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := cost_pos hk
  support_nonempty := fun p => by
    have h : (Finset.univ.filter fun i => p ∈ prop7Approvals k i) = V p := by
      ext i; rw [Finset.mem_filter, mem_V]; simp
    rw [h, ← Finset.card_pos, card_V]; cases p <;> simp [sz]

variable (hk : 0 < k)

theorem supp (p : Prop7Project k) : supporters (I7 hk) p = V p := by
  ext i; rw [supporters, Finset.mem_filter, mem_V]; simp; rfl

theorem card_supp (p : Prop7Project k) : (supporters (I7 hk) p).card = sz p := by
  rw [supp, card_V]

theorem sz_le (p : Prop7Project k) : sz p ≤ 40 := by cases p <;> simp [sz]

theorem c1 (j : Fin 50) : (I7 hk).cost (.type1 j) = 1 := rfl
theorem c2 (S : TenSet) (x) : (I7 hk).cost (.type2 S x) = 1 / (prop7Lambda k : ℝ) := rfl
theorem c3 (S : FortySet) (x) : (I7 hk).cost (.type3 S x) = 39 / (40 * prop7Lambda k : ℝ) := rfl
theorem c4 : (I7 hk).cost .type4 = 11 := rfl

theorem cost_le_one_of_ne4 (p : Prop7Project k) (hp : p ≠ .type4) : (I7 hk).cost p ≤ 1 := by
  have hl : (1 : ℝ) ≤ prop7Lambda k := by exact_mod_cast lam_pos hk
  cases p with
  | type1 j => rw [c1]
  | type2 S x => rw [c2, div_le_one (by linarith)]; exact hl
  | type3 S x => rw [c3, div_le_one (by linarith)]; linarith
  | type4 => exact absurd rfl hp

/-! Greedy. -/

def G (m : ℕ) : Finset (Prop7Project k) :=
  (Finset.univ.filter fun j : Fin 50 => j.val < m).image Prop7Project.type1

theorem mem_G (m : ℕ) (p : Prop7Project k) : p ∈ G m ↔ ∃ j : Fin 50, j.val < m ∧ p = .type1 j := by
  unfold G; rw [Finset.mem_image]; simp [eq_comm]

theorem costSet_G (m : ℕ) (hm : m ≤ 50) : costSet (I7 hk) (G m) = m := by
  unfold G costSet
  rw [Finset.sum_image (fun a _ b _ h => by injection h)]
  rw [Finset.sum_congr rfl fun j _ => c1 hk j, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Finset.univ.filter fun j : Fin 50 => j.val < m).card = m := by
    rw [Fin.card_filter_val_lt]; omega
  rw [this]

theorem G50 : G 50 = prop7Preselected k := by
  ext p; rw [mem_G]; unfold prop7Preselected; rw [Finset.mem_filter]
  cases p <;> simp

theorem greedy_tail (m : ℕ) (hm : m ≤ 50) : LargeTieGreedyRun (I7 hk) 50 (G m) (G 50) := by
  induction h : 50 - m generalizing m with
  | zero =>
    have : m = 50 := by omega
    subst this
    refine LargeTieGreedyRun.stop _ fun p hp => ?_
    rw [costSet_G hk 50 le_rfl]
    have := (I7 hk).cost_pos p
    push_cast; linarith
  | succ d ih =>
    have hm' : m < 50 := by omega
    have hins : insert (Prop7Project.type1 (k := k) ⟨m, hm'⟩) (G m) = G (m + 1) := by
      ext p; rw [Finset.mem_insert, mem_G, mem_G]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨_, by simp, rfl⟩
        · exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjm : j.val < m
        · exact Or.inr ⟨j, hjm, rfl⟩
        · left; congr 1; ext; simp; omega
    have haff : AffordableAt (I7 hk) 50 (G m) (Prop7Project.type1 (k := k) ⟨m, hm'⟩) := by
      refine ⟨?_, ?_⟩
      · rw [mem_G]; rintro ⟨j, hj, h⟩; injection h with h; rw [← h] at hj; simp at hj
      · rw [costSet_G hk m hm, c1]
        have : (m : ℝ) ≤ 49 := by exact_mod_cast (by omega : m ≤ 49)
        linarith
    have hmax : MaxSupportAffordable (I7 hk) 50 (G m) (Prop7Project.type1 (k := k) ⟨m, hm'⟩) :=
      ⟨haff, fun q _ => by rw [card_supp, card_supp]; exact sz_le q⟩
    refine LargeTieGreedyRun.step _ _ _ ⟨hmax, fun q hq => ?_⟩ ?_
    · have h40 := hq.2 _ haff
      rw [card_supp, card_supp] at h40
      rw [c1]
      apply cost_le_one_of_ne4 hk
      rintro rfl; simp [sz] at h40
    · rw [hins]; exact ih (m + 1) (by omega) (by omega)

theorem greedy : IsLargeTieGreedyOutcome (I7 hk) 50 ∅ (prop7Preselected k) := by
  rw [← G50]
  have : (∅ : Finset (Prop7Project k)) = G 0 := by
    ext p; rw [mem_G]; simp
  rw [this]; exact greedy_tail hk 0 (by norm_num)

/-! The MES-Style pre-allocation, for every order. -/

def Eset (s : MESStyleState 100 (Prop7Project k)) : Finset (Fin 50) :=
  Finset.univ.filter fun j => Prop7Project.type1 j ∈ s.processed ∧ s.paid (lift j) = 1 / 40

def Inv (s : MESStyleState 100 (Prop7Project k)) : Prop :=
  (∀ p ∈ s.processed, ∃ j, p = Prop7Project.type1 j) ∧
  (∀ i : Fin 100, 61 ≤ i.val → s.remaining i = 1 - ((min s.processed.card 40 : ℕ) : ℝ) / 40 ∧
      s.paid i = ((min s.processed.card 40 : ℕ) : ℝ) / 40) ∧
  (∀ i : Fin 100, 50 ≤ i.val → i.val ≤ 60 → s.remaining i = 1 ∧ s.paid i = 0) ∧
  (∀ j : Fin 50, Prop7Project.type1 j ∉ s.processed → s.remaining (lift j) = 1 ∧ s.paid (lift j) = 0) ∧
  (∀ j : Fin 50, Prop7Project.type1 j ∈ s.processed →
      (s.remaining (lift j) = 39 / 40 ∧ s.paid (lift j) = 1 / 40) ∨
      (s.remaining (lift j) = 0 ∧ s.paid (lift j) = 1)) ∧
  (Eset s).card = min s.processed.card 40

theorem inv_start : Inv (k := k) (mesStyleStart (n := 100) 100) := by
  have h1 : (100 : ℝ) / ((100 : ℕ) : ℝ) = 1 := by norm_num
  refine ⟨by simp [mesStyleStart], fun i _ => ?_, fun i _ _ => ?_, fun j _ => ?_, fun j h => ?_, ?_⟩
  · simp [mesStyleStart, h1]
  · simp [mesStyleStart, h1]
  · simp [mesStyleStart, h1]
  · simp [mesStyleStart] at h
  · simp [Eset, mesStyleStart]

theorem lift_mem_H (j : Fin 50) : lift j ∉ H := by simp [H, lift]; omega

theorem lift_inj {a b : Fin 50} (h : lift a = lift b) : a = b := liftEmb.injective h

theorem supp1_mem (j : Fin 50) (i : Fin 100) :
    i ∈ supporters (I7 hk) (.type1 j) ↔ (i = lift j ∨ 61 ≤ i.val) := by
  rw [supp]; simp [V, H]

theorem processed_card_le (s : MESStyleState 100 (Prop7Project k))
    (h : ∀ p ∈ s.processed, ∃ j, p = Prop7Project.type1 j) (j0 : Fin 50)
    (hj0 : Prop7Project.type1 j0 ∉ s.processed) : s.processed.card ≤ 49 := by
  have : s.processed ⊆ (Finset.univ.erase j0).image Prop7Project.type1 := by
    intro p hp
    obtain ⟨j, rfl⟩ := h p hp
    rw [Finset.mem_image]
    refine ⟨j, Finset.mem_erase.2 ⟨fun hj => hj0 (hj ▸ hp), Finset.mem_univ _⟩, rfl⟩
  calc s.processed.card ≤ ((Finset.univ.erase j0).image Prop7Project.type1).card := Finset.card_le_card this
    _ ≤ (Finset.univ.erase j0).card := Finset.card_image_le
    _ = 49 := by simp

theorem inv_step (s t : MESStyleState 100 (Prop7Project k)) (j0 : Fin 50)
    (hs : Inv s) (hst : MESStyleStep (I7 hk) (.type1 j0) s t) : Inv t := by
  obtain ⟨hA, hH, hW, hU, hP, hE⟩ := hs
  obtain ⟨hnot, htp, hbr⟩ := hst
  set m := s.processed.card with hm
  have hm49 := processed_card_le s hA j0 hnot
  have hcard : t.processed.card = m + 1 := by rw [htp, Finset.card_insert_of_notMem hnot]
  have hcost : (I7 hk).cost (.type1 j0) = 1 := rfl
  -- remaining of supporters
  have hr0 : s.remaining (lift j0) = 1 := (hU j0 hnot).1
  set μ : ℝ := ((min m 40 : ℕ) : ℝ) with hμ
  have hμ40 : μ ≤ 40 := by rw [hμ]; exact_mod_cast min_le_right _ _
  have hμ0 : 0 ≤ μ := by positivity
  have hsum_split : ∀ f : Fin 100 → ℝ, ∑ i ∈ supporters (I7 hk) (.type1 j0), f i = f (lift j0) + ∑ i ∈ H, f i := by
    intro f; rw [supp]; exact Finset.sum_insert (lift_mem_H j0)
  have hHval : ∀ i ∈ H, s.remaining i = 1 - μ / 40 := fun i hi => (hH i (by simpa [H] using hi)).1
  have hHcard : ((H.card : ℕ) : ℝ) = 39 := by rw [card_H]; norm_num
  -- the second branch is impossible
  rcases hbr with ⟨-, ρ, ⟨hρ0, hρ⟩, htr, htpd⟩ | ⟨hlt, -⟩
  swap
  · exfalso
    rw [hsum_split, hr0, Finset.sum_congr rfl hHval, Finset.sum_const, nsmul_eq_mul, hHcard, hcost] at hlt
    nlinarith
  rw [hcost, mul_one, hsum_split] at hρ
  dsimp only at hρ
  rw [hr0, Finset.sum_congr rfl fun i hi => by rw [hHval i hi]] at hρ
  rw [Finset.sum_const, nsmul_eq_mul, hHcard] at hρ
  -- payments: `a` for voter j0, `b` for each high voter
  obtain ⟨pa, pb, hpa, hpb, hcase⟩ : ∃ pa pb : ℝ, min 1 ρ = pa ∧ min (1 - μ / 40) ρ = pb ∧
      ((m < 40 ∧ pa = 1 / 40 ∧ pb = 1 / 40) ∨ (40 ≤ m ∧ pa = 1 ∧ pb = 0)) := by
    refine ⟨_, _, rfl, rfl, ?_⟩
    by_cases hm40 : m < 40
    · left
      have hμm : μ = m := by rw [hμ, min_eq_left hm40.le]
      have ha : 1 / 40 ≤ 1 - μ / 40 := by
        rw [hμm]; have : (m : ℝ) ≤ 39 := by exact_mod_cast (by omega : m ≤ 39)
        linarith
      have hρeq : ρ = 1 / 40 := by
        rcases lt_trichotomy ρ (1 / 40) with h | h | h
        · exfalso
          have e1 := min_le_right (1 : ℝ) ρ
          have e2 := min_le_right (1 - μ / 40) ρ
          nlinarith
        · exact h
        · exfalso
          have e1 : 1 / 40 < min 1 ρ := lt_min (by norm_num) h
          have e2 : 1 / 40 ≤ min (1 - μ / 40) ρ := le_min ha h.le
          nlinarith
      refine ⟨hm40, ?_, ?_⟩
      · rw [hρeq]; norm_num
      · rw [hρeq]; exact min_eq_right ha
    · right
      have hμm : μ = 40 := by rw [hμ, min_eq_right (by omega)]; norm_num
      have hb : min (1 - μ / 40) ρ = 0 := by rw [hμm]; norm_num; exact hρ0
      rw [hb] at hρ
      refine ⟨by omega, by linarith, hb⟩
  rw [hpa, hpb] at hρ
  -- describe the new state
  have hrem : ∀ i, t.remaining i = if i ∈ supporters (I7 hk) (.type1 j0) then
      s.remaining i - min (s.remaining i) (ρ * 1) else s.remaining i := by
    intro i; rw [htr]; rfl
  have hpaid : ∀ i, t.paid i = if i ∈ supporters (I7 hk) (.type1 j0) then
      s.paid i + min (s.remaining i) (ρ * 1) else s.paid i := by
    intro i; rw [htpd]; rfl
  simp only [mul_one] at hrem hpaid
  have hmin_hi : ∀ i : Fin 100, 61 ≤ i.val → min (s.remaining i) ρ = pb := by
    intro i hi; rw [(hH i hi).1, ← hpb]
  have hmin_j0 : min (s.remaining (lift j0)) ρ = pa := by rw [hr0, hpa]
  have hlift_lt (j : Fin 50) : (lift j).val < 50 := j.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [htp, Finset.mem_insert] at hp
    rcases hp with rfl | hp; · exact ⟨j0, rfl⟩
    exact hA p hp
  · intro i hi
    have hs : i ∈ supporters (I7 hk) (.type1 j0) := (supp1_mem hk j0 i).2 (Or.inr hi)
    rw [hrem, hpaid, if_pos hs, if_pos hs, hmin_hi i hi, (hH i hi).1, (hH i hi).2, hcard]
    rcases hcase with ⟨hm40, -, hb⟩ | ⟨hm40, -, hb⟩
    · rw [hb, hμ, min_eq_left hm40.le, min_eq_left (by omega : m + 1 ≤ 40)]; push_cast; constructor <;> ring
    · rw [hb, hμ, min_eq_right hm40, min_eq_right (by omega : 40 ≤ m + 1)]; simp
  · intro i hi1 hi2
    have hs : i ∉ supporters (I7 hk) (.type1 j0) := by
      rw [supp1_mem]; rintro (rfl | h)
      · have := hlift_lt j0; omega
      · omega
    rw [hrem, hpaid, if_neg hs, if_neg hs]; exact hW i hi1 hi2
  · intro j hj
    have hjne : j ≠ j0 := by rintro rfl; rw [htp] at hj; exact hj (Finset.mem_insert_self _ _)
    have hjs : Prop7Project.type1 j ∉ s.processed := by
      intro h; rw [htp] at hj; exact hj (Finset.mem_insert_of_mem h)
    have hs : lift j ∉ supporters (I7 hk) (.type1 j0) := by
      rw [supp1_mem]; rintro (h | h)
      · exact hjne (lift_inj h)
      · have := hlift_lt j; omega
    rw [hrem, hpaid, if_neg hs, if_neg hs]; exact hU j hjs
  · intro j hj
    rw [htp, Finset.mem_insert] at hj
    by_cases hjj : j = j0
    · subst hjj
      have hs : lift j ∈ supporters (I7 hk) (.type1 j) := (supp1_mem hk j _).2 (Or.inl rfl)
      rw [hrem, hpaid, if_pos hs, if_pos hs, hmin_j0, hr0, (hU j hnot).2]
      rcases hcase with ⟨-, ha, -⟩ | ⟨-, ha, -⟩
      · left; rw [ha]; constructor <;> norm_num
      · right; rw [ha]; constructor <;> norm_num
    · have hjs : Prop7Project.type1 j ∈ s.processed := by
        rcases hj with h | h
        · exact absurd (by injection h) hjj
        · exact h
      have hs : lift j ∉ supporters (I7 hk) (.type1 j0) := by
        rw [supp1_mem]; rintro (h | h)
        · exact hjj (lift_inj h)
        · have := hlift_lt j; omega
      rw [hrem, hpaid, if_neg hs, if_neg hs]; exact hP j hjs
  · -- the count of early payers
    have hpaid_other : ∀ j : Fin 50, j ≠ j0 → t.paid (lift j) = s.paid (lift j) := by
      intro j hj
      have hs : lift j ∉ supporters (I7 hk) (.type1 j0) := by
        rw [supp1_mem]; rintro (h | h)
        · exact hj (lift_inj h)
        · have := hlift_lt j; omega
      rw [hpaid, if_neg hs]
    have hpaid0 : t.paid (lift j0) = pa := by
      have hs : lift j0 ∈ supporters (I7 hk) (.type1 j0) := (supp1_mem hk j0 _).2 (Or.inl rfl)
      rw [hpaid, if_pos hs, hmin_j0, (hU j0 hnot).2, zero_add]
    have hj0E : j0 ∉ Eset s := by
      simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]; intro h; exact absurd h hnot
    rw [hcard]
    rcases hcase with ⟨hm40, ha, -⟩ | ⟨hm40, ha, -⟩
    · have : Eset t = insert j0 (Eset s) := by
        ext j
        simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hjj : j = j0
        · subst hjj; simp [htp, hpaid0, ha]
        · rw [hpaid_other j hjj, htp, Finset.mem_insert]
          simp only [hjj, false_or]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd (by injection h) hjj
            · exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
      rw [this, Finset.card_insert_of_notMem hj0E, hE, min_eq_left hm40.le,
        min_eq_left (by omega : m + 1 ≤ 40)]
    · have : Eset t = Eset s := by
        ext j
        simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hjj : j = j0
        · subst hjj; simp only [hpaid0, ha]; norm_num
          intro h; exact absurd h hnot
        · rw [hpaid_other j hjj, htp, Finset.mem_insert]
          constructor
          · rintro ⟨h | h, h'⟩
            · exact absurd (by injection h) hjj
            · exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
      rw [this, hE, min_eq_right hm40, min_eq_right (by omega : 40 ≤ m + 1)]

theorem run_mono (s u : MESStyleState 100 (Prop7Project k)) (h : MESStyleRun (I7 hk) s u) :
    s.processed ⊆ u.processed := by
  induction h with
  | refl => exact le_rfl
  | step s t u p hst _ ih =>
    intro x hx; apply ih; rw [hst.2.1]; exact Finset.mem_insert_of_mem hx

theorem inv_run (s u : MESStyleState 100 (Prop7Project k)) (h : MESStyleRun (I7 hk) s u)
    (hu : ∀ p ∈ u.processed, ∃ j, p = Prop7Project.type1 j) (hs : Inv s) : Inv u := by
  induction h with
  | refl => exact hs
  | step s t u p hst hrest ih =>
    apply ih hu
    have hp : p ∈ u.processed := run_mono hk t u hrest (by rw [hst.2.1]; exact Finset.mem_insert_self _ _)
    obtain ⟨j, rfl⟩ := hu p hp
    exact inv_step hk s t j hs hst

/-- The structure of every MES-Style payment on the Greedy output. -/
theorem mesStyle_structure (π : Fin 100 → ℝ)
    (h : IsMESStylePayment (I7 hk) 100 (prop7Preselected k) π) :
    ∃ E : Finset (Fin 50), E.card = 40 ∧
      (∀ i : Fin 100, 61 ≤ i.val → π i = 1) ∧
      (∀ i : Fin 100, 50 ≤ i.val → i.val ≤ 60 → π i = 0) ∧
      (∀ j ∈ E, π (lift j) = 1 / 40) ∧ (∀ j ∉ E, π (lift j) = 1) := by
  obtain ⟨u, hrun, hproc, hpaid⟩ := h
  have hu : ∀ p ∈ u.processed, ∃ j, p = Prop7Project.type1 j := by
    intro p hp; rw [hproc] at hp; unfold prop7Preselected at hp; rw [Finset.mem_filter] at hp
    cases p with
    | type1 j => exact ⟨j, rfl⟩
    | _ => simp at hp
  obtain ⟨-, hH, hW, -, hP, hE⟩ := inv_run hk _ u hrun hu inv_start
  have hcard : u.processed.card = 50 := by
    rw [hproc, ← G50, G]
    rw [Finset.card_image_of_injective _ (fun a b h => by injection h)]
    simp
  have hmem : ∀ j : Fin 50, Prop7Project.type1 j ∈ u.processed := by
    intro j; rw [hproc, ← G50, mem_G]; exact ⟨j, j.2, rfl⟩
  refine ⟨Eset u, by rw [hE, hcard]; rfl, fun i hi => ?_, fun i h1 h2 => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [← hpaid, (hH i hi).2, hcard]; norm_num
  · rw [← hpaid, (hW i h1 h2).2]
  · rw [← hpaid]; simp only [Eset, Finset.mem_filter] at hj; exact hj.2.2
  · rw [← hpaid]
    rcases hP j (hmem j) with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd (by simp only [Eset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hmem j, h⟩) hj
    · exact h

/-! The rebalanced budgets are forced. -/

def bstar (E : Finset (Fin 50)) (i : Fin 100) : ℝ :=
  if h : i.val < 50 then (if (⟨i.val, h⟩ : Fin 50) ∈ E then 39 / 40 else 0)
  else if i.val ≤ 60 then 1 else 0

theorem bstar_lift (E : Finset (Fin 50)) (j : Fin 50) :
    bstar E (lift j) = if j ∈ E then 39 / 40 else 0 := by
  unfold bstar; rw [dif_pos (show (lift j).val < 50 from j.2)]; rfl

theorem sum_bstar (E : Finset (Fin 50)) (hE : E.card = 40) : ∑ i, bstar E i = 50 := by
  rw [show (∑ i : Fin 100, bstar E i) = ∑ i : Fin (50 + 50), bstar E i from rfl, Fin.sum_univ_add]
  have e1 : ∀ j : Fin 50, bstar E (Fin.castAdd 50 j) = if j ∈ E then 39 / 40 else 0 := by
    intro j; exact bstar_lift E j
  have e2 : ∀ j : Fin 50, bstar E (Fin.natAdd 50 j) = if j.val ≤ 10 then 1 else 0 := by
    intro j; unfold bstar
    rw [dif_neg (by simp [Fin.natAdd])]
    simp only [Fin.natAdd, Fin.val_mk]
    by_cases h : j.val ≤ 10
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h]
  rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_congr rfl fun j _ => e2 j]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hE]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : (Finset.univ.filter fun j : Fin 50 => j.val ≤ 10).card = 11 := by decide
  rw [this]; norm_num

theorem pi_bstar (π : Fin 100 → ℝ) (E : Finset (Fin 50))
    (h1 : ∀ i : Fin 100, 61 ≤ i.val → π i = 1)
    (h2 : ∀ i : Fin 100, 50 ≤ i.val → i.val ≤ 60 → π i = 0)
    (h3 : ∀ j ∈ E, π (lift j) = 1 / 40) (h4 : ∀ j ∉ E, π (lift j) = 1) (i : Fin 100) :
    π i + bstar E i = 1 := by
  by_cases hi : i.val < 50
  · have : i = lift ⟨i.val, hi⟩ := rfl
    rw [this, bstar_lift]
    by_cases hj : (⟨i.val, hi⟩ : Fin 50) ∈ E
    · rw [h3 _ hj, if_pos hj]; norm_num
    · rw [h4 _ hj, if_neg hj]; norm_num
  · unfold bstar; rw [dif_neg hi]
    by_cases h60 : i.val ≤ 60
    · rw [if_pos h60, h2 i (by omega) h60]; norm_num
    · rw [if_neg h60, h1 i (by omega)]; norm_num

theorem b_forced (π b : Fin 100 → ℝ) (E : Finset (Fin 50)) (hE : E.card = 40)
    (hpb : ∀ i, π i + bstar E i = 1)
    (hb : IsPreallocationProfile (I7 hk) (prop7Preselected k) (1 / 2) π b) : b = bstar E := by
  obtain ⟨-, -, ⟨hb0, hbs⟩, L, ⟨hL, -⟩, hmax⟩ := hb
  have hbstar : BudgetProfile (I7 hk) (1 / 2) (bstar E) := by
    refine ⟨fun i => ?_, ?_⟩
    · unfold bstar; split_ifs <;> norm_num
    · rw [sum_bstar E hE]; show (50 : ℝ) = 1 / 2 * 100; norm_num
  have h1L : 1 ≤ L := hmax _ 1 hbstar ⟨fun i => (hpb i).ge, ⟨0, hpb 0⟩⟩
  have hge : ∀ i ∈ (Finset.univ : Finset (Fin 100)), π i + bstar E i ≤ π i + b i :=
    fun i _ => by rw [hpb i]; linarith [hL i]
  have hsum : ∑ i, (π i + bstar E i) = ∑ i, (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hbs, sum_bstar E hE]
    show _ + (50 : ℝ) = _ + 1 / 2 * 100; norm_num
  have := (Finset.sum_eq_sum_iff_of_le hge).1 hsum
  funext i
  have := this i (Finset.mem_univ _)
  linarith

/-! The MES run on the forced budgets. -/

section Run

variable (E : Finset (Fin 50)) (hE : E.card = 40)

def E' : FortySet := ⟨E, hE⟩
def SE : Finset (Fin 100) := E.map liftEmb

def c3v (k : ℕ) : ℝ := 39 / (40 * prop7Lambda k : ℝ)

def C (t : ℕ) : Finset (Prop7Project k) :=
  prop7Preselected k ∪
    (Finset.univ.filter fun x : Fin (40 * prop7Lambda k) => x.val < t).image (Prop7Project.type3 (E' E hE))

def rr (t : ℕ) (i : Fin 100) : ℝ := bstar E i - (if i ∈ SE E then (t : ℝ) * (c3v k / 40) else 0)

def T (t : ℕ) : MESState 100 (Prop7Project k) := ⟨C E hE t, rr (k := k) E t⟩

theorem state_ext {s u : MESState 100 (Prop7Project k)} (h1 : s.chosen = u.chosen)
    (h2 : s.remaining = u.remaining) : s = u := by
  cases s; cases u; simp_all

theorem supp3 (x : Fin (40 * prop7Lambda k)) :
    supporters (I7 hk) (.type3 (E' E hE) x) = SE E := by rw [supp]; rfl

theorem bstar_SE (i : Fin 100) (hi : i ∈ SE E) : bstar E i = 39 / 40 := by
  unfold SE at hi; rw [Finset.mem_map] at hi
  obtain ⟨j, hj, rfl⟩ := hi
  show bstar E (lift j) = _
  rw [bstar_lift, if_pos hj]

theorem W_not_SE (i : Fin 100) (hi : i ∈ W) : i ∉ SE E := by
  unfold SE; rw [Finset.mem_map]; rintro ⟨j, -, rfl⟩
  simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have h1 : (liftEmb j).val = j.val := rfl
  have := j.2; omega

theorem mem_C (t : ℕ) (p : Prop7Project k) : p ∈ C E hE t ↔
    ((∃ j, p = .type1 j) ∨ ∃ x : Fin (40 * prop7Lambda k), x.val < t ∧ p = .type3 (E' E hE) x) := by
  unfold C; rw [Finset.mem_union, Finset.mem_image]
  unfold prop7Preselected; rw [Finset.mem_filter]
  apply or_congr
  · cases p <;> simp
  · simp [eq_comm]

theorem share_ok (t : ℕ) (ht : t < 40 * prop7Lambda k) (i : Fin 100) (hi : i ∈ SE E) :
    (I7 hk).cost (.type3 (E' E hE) ⟨t, ht⟩) /
      ((supporters (I7 hk) (.type3 (E' E hE) ⟨t, ht⟩)).card : ℝ) ≤ (T (k := k) E hE t).remaining i := by
  have hl : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  rw [card_supp, c3]
  show _ ≤ rr E t i
  unfold rr; rw [bstar_SE E i hi, if_pos hi]
  unfold c3v
  have ht' : ((t : ℕ) : ℝ) + 1 ≤ 40 * prop7Lambda k := by exact_mod_cast ht
  simp only [sz]
  have e : (39 : ℝ) / (40 * prop7Lambda k) / ((40 : ℕ) : ℝ) = 39 / (1600 * prop7Lambda k) := by
    push_cast; field_simp; ring
  have e2 : (t : ℝ) * (39 / (40 * prop7Lambda k) / 40) = 39 * t / (1600 * prop7Lambda k) := by
    field_simp; ring
  rw [e, e2, div_le_iff₀ (by positivity)]
  rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
  nlinarith

theorem T_step_sel (t : ℕ) (ht : t < 40 * prop7Lambda k) :
    MESSelects (I7 hk) (I7 hk).cost (T E hE t) (.type3 (E' E hE) ⟨t, ht⟩)
      (1 / ((supporters (I7 hk) (.type3 (E' E hE) ⟨t, ht⟩)).card : ℝ)) := by
  have hl : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  apply MESGen7.selects_equal
  · show _ ∉ C E hE t
    rw [mem_C]; rintro (⟨j, h⟩ | ⟨x, hx, h⟩)
    · cases h
    · injection h with _ h; rw [← h] at hx; simp at hx
  · intro i hi
    rw [supp3] at hi
    exact share_ok hk E hE t ht i hi
  · intro q _; rw [card_supp, card_supp]; exact sz_le q

theorem T_step_next (t : ℕ) (ht : t < 40 * prop7Lambda k) :
    T E hE (t + 1) = mesNext (I7 hk) (I7 hk).cost (T E hE t) (.type3 (E' E hE) ⟨t, ht⟩)
      (1 / ((supporters (I7 hk) (.type3 (E' E hE) ⟨t, ht⟩)).card : ℝ)) := by
  apply state_ext
  · show C E hE (t + 1) = insert _ (C E hE t)
    ext p; rw [Finset.mem_insert, mem_C, mem_C]
    constructor
    · rintro (h | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hxt : x.val < t
        · exact Or.inr (Or.inr ⟨x, hxt, rfl⟩)
        · left; congr 1; ext; simp; omega
    · rintro (rfl | h | ⟨x, hx, rfl⟩)
      · exact Or.inr ⟨_, by simp, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, by omega, rfl⟩
  · funext i
    by_cases hi : i ∈ SE E
    · have his : i ∈ supporters (I7 hk) (.type3 (E' E hE) ⟨t, ht⟩) := by rw [supp3]; exact hi
      rw [MESGen7.next_rem_supp _ _ _ _ his]
      · rw [card_supp, c3]
        show rr E (t + 1) i = rr E t i - _
        unfold rr c3v; rw [if_pos hi, if_pos hi]; simp only [sz]; push_cast; ring
      · exact share_ok hk E hE t ht i hi
    · have his : i ∉ supporters (I7 hk) (.type3 (E' E hE) ⟨t, ht⟩) := by rw [supp3]; exact hi
      rw [MESGen7.next_rem_not _ _ _ _ _ his]
      show rr E (t + 1) i = rr E t i
      unfold rr; rw [if_neg hi, if_neg hi]

include hk in
theorem rr_end (i : Fin 100) :
    rr (k := k) E (40 * prop7Lambda k) i = if i ∈ W then 1 else 0 := by
  have hl : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  unfold rr
  by_cases hi : i ∈ SE E
  · rw [if_pos hi, bstar_SE E i hi, if_neg (fun h => W_not_SE E i h hi)]
    unfold c3v; push_cast; field_simp; ring
  · rw [if_neg hi, sub_zero]
    unfold bstar
    by_cases h50 : i.val < 50
    · rw [dif_pos h50, if_neg, if_neg]
      · simp [W]; omega
      · intro hj; apply hi; unfold SE; rw [Finset.mem_map]; exact ⟨_, hj, rfl⟩
    · rw [dif_neg h50]
      by_cases h60 : i.val ≤ 60
      · rw [if_pos h60, if_pos]; simp [W]; omega
      · rw [if_neg h60, if_neg]; simp [W]; omega

theorem supp_not_W (q : Prop7Project k) (hq : q ≠ .type4) (i : Fin 100)
    (hi : i ∈ supporters (I7 hk) q) : i ∉ W := by
  rw [supp] at hi
  intro hW; simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hW
  cases q with
  | type1 j =>
    simp only [V, Finset.mem_insert, H, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with rfl | h
    · simp [lift] at hW; omega
    · omega
  | type2 S x => rw [V, mem_map_lift] at hi; obtain ⟨h, -⟩ := hi; omega
  | type3 S x => rw [V, mem_map_lift] at hi; obtain ⟨h, -⟩ := hi; omega
  | type4 => exact hq rfl

theorem card4 : ((supporters (I7 hk) (Prop7Project.type4 (k := k))).card : ℝ) = 11 := by
  rw [card_supp]; rfl

def uEnd : MESState 100 (Prop7Project k) :=
  mesNext (I7 hk) (I7 hk).cost (T E hE (40 * prop7Lambda k)) .type4
    (1 / ((supporters (I7 hk) (Prop7Project.type4 (k := k))).card : ℝ))

theorem sel4 : MESSelects (I7 hk) (I7 hk).cost (T E hE (40 * prop7Lambda k)) .type4
    (1 / ((supporters (I7 hk) (Prop7Project.type4 (k := k))).card : ℝ)) := by
  apply MESGen7.selects_equal
  · show _ ∉ C E hE _
    rw [mem_C]; rintro (⟨j, h⟩ | ⟨x, -, h⟩) <;> cases h
  · intro i hi
    rw [card4, c4]
    show _ ≤ rr E _ i
    rw [rr_end hk, if_pos (by rw [supp] at hi; exact hi)]; norm_num
  · rintro q ⟨-, hf⟩
    by_cases hq : q = .type4
    · rw [hq]
    · exfalso
      have h0 : SupporterFunds (I7 hk) (T E hE (40 * prop7Lambda k)) q = 0 := by
        unfold SupporterFunds
        refine Finset.sum_eq_zero fun i hi => ?_
        show rr E _ i = 0
        rw [rr_end hk, if_neg (supp_not_W hk q hq i hi)]
      rw [h0] at hf
      exact absurd hf (not_le.2 ((I7 hk).cost_pos q))

theorem uEnd_zero (i : Fin 100) : (uEnd hk E hE).remaining i = 0 := by
  unfold uEnd
  by_cases hi : i ∈ supporters (I7 hk) (Prop7Project.type4 (k := k))
  · rw [MESGen7.next_rem_supp _ _ _ _ hi]
    · rw [card4, c4]; show rr E _ i - _ = _
      rw [rr_end hk, if_pos (by rw [supp] at hi; exact hi)]; norm_num
    · rw [card4, c4]; show _ ≤ rr E _ i
      rw [rr_end hk, if_pos (by rw [supp] at hi; exact hi)]; norm_num
  · rw [MESGen7.next_rem_not _ _ _ _ _ hi]
    show rr E _ i = 0
    rw [rr_end hk, if_neg (by rw [supp] at hi; exact hi)]

theorem tail (t : ℕ) (ht : t ≤ 40 * prop7Lambda k) : MESRun (I7 hk) (I7 hk).cost (T E hE t) (uEnd hk E hE) := by
  induction h : 40 * prop7Lambda k - t generalizing t with
  | zero =>
    have : t = 40 * prop7Lambda k := by omega
    subst this
    exact MESRun.step _ _ _ _ _ (sel4 hk E hE) rfl (MESRun.refl _)
  | succ d ih =>
    have ht' : t < 40 * prop7Lambda k := by omega
    exact MESRun.step (T E hE t) (T E hE (t + 1)) _ _ _ (T_step_sel hk E hE t ht')
      (T_step_next hk E hE t ht') (ih (t + 1) (by omega) (by omega))

theorem T0 : T (k := k) E hE 0 = ⟨prop7Preselected k, bstar E⟩ := by
  apply state_ext
  · show C E hE 0 = _
    ext p; rw [mem_C]; unfold prop7Preselected; rw [Finset.mem_filter]
    cases p <;> simp
  · funext i; show rr E 0 i = bstar E i; unfold rr; split_ifs <;> simp

theorem mes : IsCostMESOutcome (I7 hk) (prop7Preselected k) (bstar E) (uEnd hk E hE).chosen := by
  refine ⟨uEnd hk E hE, ?_, ?_, rfl⟩
  · rw [← T0 E hE]; exact tail hk E hE 0 (by omega)
  · intro p _
    unfold SupporterFunds
    rw [Finset.sum_eq_zero fun i _ => uEnd_zero hk E hE i]
    exact (I7 hk).cost_pos p

theorem mem_uEnd (p : Prop7Project k) : p ∈ (uEnd hk E hE).chosen ↔
    (p = .type4 ∨ (∃ j, p = .type1 j) ∨ ∃ x, p = .type3 (E' E hE) x) := by
  show p ∈ insert _ (C E hE _) ↔ _
  rw [Finset.mem_insert, mem_C]
  apply or_congr Iff.rfl; apply or_congr Iff.rfl
  constructor
  · rintro ⟨x, -, h⟩; exact ⟨x, h⟩
  · rintro ⟨x, h⟩; exact ⟨x, x.2, h⟩

/-! The violation of EJR up to `k`. -/

def Nstar : Finset (Fin 50) := Finset.univ \ E

theorem mem_Nstar (j : Fin 50) : j ∈ Nstar E ↔ j ∉ E := by simp [Nstar]

include hE in
theorem Nstar_card : (Nstar E).card = 10 := by
  rw [Nstar, Finset.card_sdiff_of_subset (Finset.subset_univ _), hE]; simp

def NS : TenSet := ⟨Nstar E, Nstar_card E hE⟩

def Nset : Finset (Fin 100) := (Nstar E).map liftEmb

include hE in
theorem Nset_card : (Nset E).card = 10 := by rw [Nset, Finset.card_map, Nstar_card E hE]

theorem mem_Nset (i : Fin 100) : i ∈ Nset E ↔ ∃ j : Fin 50, j ∉ E ∧ i = lift j := by
  unfold Nset; rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, (mem_Nstar E j).1 hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, (mem_Nstar E j).2 hj, rfl⟩

def Tset : Finset (Prop7Project k) := Finset.univ.image (Prop7Project.type2 (NS E hE))

theorem mem_Tset (p : Prop7Project k) : p ∈ Tset E hE ↔ ∃ x, p = .type2 (NS E hE) x := by
  unfold Tset; rw [Finset.mem_image]; simp [eq_comm]

theorem Tset_card : (Tset (k := k) E hE).card = 5 * prop7Lambda k := by
  unfold Tset; rw [Finset.card_image_of_injective _ (fun a b h => by injection h)]; simp

theorem Tset_cost : costSet (I7 hk) (Tset E hE) = 5 := by
  have hl : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  have hc : ∀ p ∈ Tset E hE, (I7 hk).cost p = 1 / (prop7Lambda k : ℝ) := by
    intro p hp; obtain ⟨x, rfl⟩ := (mem_Tset E hE p).1 hp; exact c2 hk _ x
  unfold costSet
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, Tset_card]
  push_cast; field_simp

theorem Tset_common : Tset E hE ⊆ commonApproved (I7 hk) (Nset E) :=
  MESGen7.subset_common_of (I7 hk) (Nset E) (Tset E hE) fun p hp i hi => by
  cases (mem_Tset E hE p).1 hp with
  | intro x hx =>
  cases (mem_Nset E i).1 hi with
  | intro j hj' =>
  rw [hx, hj'.2]
  have hj := hj'.1
  show _ ∈ prop7Approvals k (lift j)
  rw [app2]; exact ⟨j.2, (mem_Nstar E j).2 hj⟩

theorem Tset_out : Tset E hE ∩ (uEnd hk E hE).chosen = ∅ := by
  ext p; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hp; obtain ⟨x, rfl⟩ := (mem_Tset E hE p).1 hp
  rw [mem_uEnd]; rintro (h | ⟨j, h⟩ | ⟨x, h⟩) <;> cases h

theorem sat_N (i : Fin 100) (j : Fin 50) (hij : i = lift j) (hj : j ∉ E) :
    costSatisfaction (I7 hk) i (uEnd hk E hE).chosen = 1 := by
  subst hij
  have : (uEnd hk E hE).chosen ∩ (I7 hk).approvals (lift j) = {Prop7Project.type1 j} := by
    ext p; rw [Finset.mem_inter, mem_uEnd, Finset.mem_singleton]
    show _ ∧ p ∈ prop7Approvals k (lift j) ↔ _
    constructor
    · rintro ⟨h | ⟨j', rfl⟩ | ⟨x, rfl⟩, hp⟩
      · subst h; rw [app4] at hp; simp [lift] at hp; omega
      · rw [app1] at hp; simp only [lift] at hp
        rcases hp with hp | hp
        · congr 1; ext; exact hp.symm
        · have := j.2; omega
      · rw [app3] at hp; obtain ⟨_, hp⟩ := hp; exact absurd hp hj
    · rintro rfl; exact ⟨Or.inr (Or.inl ⟨j, rfl⟩), by rw [app1]; left; rfl⟩
  rw [costSatisfaction, this, costSet, Finset.sum_singleton, c1]

theorem cost_unchosen (i : Fin 100) (j : Fin 50) (hij : i = lift j) (p : Prop7Project k)
    (hp : p ∈ (I7 hk).approvals i) (hno : p ∉ (uEnd hk E hE).chosen) :
    (I7 hk).cost p ≤ 1 / prop7Lambda k := by
  subst hij
  have hl : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  rw [mem_uEnd] at hno
  cases p with
  | type1 j' => exact absurd (Or.inr (Or.inl ⟨j', rfl⟩)) hno
  | type2 S x => rw [c2]
  | type3 S x => rw [c3, div_le_div_iff₀ (by positivity) hl]; nlinarith
  | type4 =>
    exfalso; change _ ∈ prop7Approvals k (lift j) at hp
    rw [app4] at hp; simp [lift] at hp; omega

theorem not_ejrk : ¬ EJRk (I7 hk) (1 / 2) k (uEnd hk E hE).chosen := by
  have hl : (0 : ℝ) < prop7Lambda k := by exact_mod_cast lam_pos hk
  have hl4 : (k : ℝ) ≤ 4 * prop7Lambda k := by exact_mod_cast lam_ge hk
  have hcoh : IsCohesive (I7 hk) (1 / 2) (Nset E) (Tset E hE) := by
    refine ⟨Finset.card_pos.1 (by rw [Nset_card E hE]; norm_num), Tset_common hk E hE, ?_⟩
    rw [Tset_cost hk E hE, Nset_card E hE]
    show (5 : ℝ) ≤ 1 / 2 * ((10 : ℕ) : ℝ) * 100 / ((100 : ℕ) : ℝ); norm_num
  refine MESGen7.ejrk_fail (I7 hk) (1 / 2) k (uEnd hk E hE).chosen (Tset E hE) (Nset E) hcoh ?_ ?_
  · rw [Tset_out hk E hE, Tset_card E hE]
    have := lam_ge hk
    simp; push_cast; omega
  · intro i hi Q hQ hQk
    cases (mem_Nset E i).1 hi with
    | intro j hj' =>
    have hc := MESGen7.costSet_le_card_mul (I7 hk) Q ((I7 hk).approvals i \ (uEnd hk E hE).chosen)
      (1 / prop7Lambda k) hQ (fun q hq => cost_unchosen hk E hE i j hj'.2 q
        (MESGen7.mem_sdiff' ((I7 hk).approvals i) (uEnd hk E hE).chosen q hq).1
        (MESGen7.mem_sdiff' ((I7 hk).approvals i) (uEnd hk E hE).chosen q hq).2)
    rw [sat_N hk E hE i j hj'.2 hj'.1, Tset_cost hk E hE]
    have hQk' : (Q.card : ℝ) ≤ k := by exact_mod_cast hQk
    have : (Q.card : ℝ) * (1 / prop7Lambda k) ≤ 4 := by
      rw [mul_one_div, div_le_iff₀ hl]; linarith
    linarith

end Run

end MSProp7

end MixedPB

open MixedPB MixedPB.MSProp7 in
attribute [local instance] Classical.propDecidable in
theorem solution (k : ℕ) (hk : 0 < k) :
    ∃ (I : Instance 100 (Prop7Project k)) (GreedyOut : Finset (Prop7Project k)),
      I.budget = 100 ∧ I.cost = prop7Cost k ∧ I.approvals = prop7Approvals k ∧
      GreedyOut = prop7Preselected k ∧
      IsLargeTieGreedyOutcome I 50 ∅ GreedyOut ∧
      (∀ π b : Fin 100 → ℝ,
        IsMESStylePayment I 100 GreedyOut π →
        IsPreallocationProfile I GreedyOut (1 / 2) π b →
          ∃ Pstar, IsCostMESOutcome I GreedyOut b Pstar ∧
            ¬ EJRk I (1 / 2) k Pstar) := by
  refine ⟨I7 hk, prop7Preselected k, rfl, rfl, rfl, rfl, greedy hk, fun π b hπ hb => ?_⟩
  obtain ⟨E, hE, h1, h2, h3, h4⟩ := mesStyle_structure hk π hπ
  have hbE := b_forced hk π b E hE (pi_bstar π E h1 h2 h3 h4) hb
  subst hbE
  exact ⟨_, mes hk E hE, not_ejrk hk E hE⟩
