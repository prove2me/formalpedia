-- Prove2me | solution 1 for MixedPB.equal_split_greedy_first_violates_ejr1_sqrt13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:19:06.993694+00:00
-- url     : https://prove2.me/submissions/276458b4-da4c-4a1a-9391-a13221eed9ea

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace E1A

/-! Parametric family in `a, m` (`1 ≤ a < m`) and a factor `θ`.  Voters `Fin (a + 2m)`:
`J = [0,a)` (zero MES budget), outsiders `O = [a, a+m)`, members `M = [a+m, a+2m)`.
Projects `Fin 6`: `0 = F` (cost `s`, approved by `J ∪ O`), `1 = q` (cost `r`, approved by `J`),
`2 = E` (cost `min m (2s)`, approved by `M`), `3,4,5` small (cost `s`, approved by `J ∪ M`),
where `s = θ(a+m)/3` and `r = a(1 - θ/3)`.  Every endowment equals `1`. -/

structure Par where
  a : ℕ
  m : ℕ
  θ : ℝ
  ha : 1 ≤ a
  ham : a < m
  hθ1 : (m : ℝ) / (a + m) < θ
  hθ2 : 3 * (a : ℝ) / (2 * a + m) < θ
  hθ3 : θ ≤ 4 / 5
  z : ℕ
  θa : ℝ
  hθa : θ ≤ θa
  hz : θ * ((a : ℝ) + 2 * m) ≤ (z : ℝ) * (θa - θ)

variable (X : Par)

def NV : ℕ := X.a + 2 * X.m + X.z

def gR : ℝ := (X.a : ℝ) + X.m
def sv : ℝ := X.θ * gR X / 3
def rv : ℝ := (X.a : ℝ) * (1 - X.θ / 3)
def cEv : ℝ := min (X.m : ℝ) (2 * sv X)

def appr (i : Fin (NV X)) : Finset (Fin 6) :=
  Finset.univ.filter fun p =>
    (i.val < X.a ∧ p.val ≠ 2) ∨ (X.a ≤ i.val ∧ i.val < X.a + X.m ∧ p.val = 0) ∨
      (X.a + X.m ≤ i.val ∧ i.val < X.a + 2 * X.m ∧ 2 ≤ p.val)

def cst (p : Fin 6) : ℝ :=
  if p.val = 0 then sv X else if p.val = 1 then rv X else if p.val = 2 then cEv X else sv X

def BG : ℝ := sv X + rv X

def bud : ℝ := BG X + ((X.m : ℝ) * (1 - sv X / gR X) + X.m + X.z)

theorem a_pos : (1 : ℝ) ≤ X.a := by exact_mod_cast X.ha
theorem am : (X.a : ℝ) + 1 ≤ X.m := by exact_mod_cast X.ham
theorem gR_pos : 0 < gR X := by have := a_pos X; have := am X; unfold gR; linarith

theorem θ_pos : 0 < X.θ := by
  have h := X.hθ1
  have : 0 ≤ (X.m : ℝ) / (X.a + X.m) := by positivity
  linarith

theorem sv_pos : 0 < sv X := by
  have := θ_pos X; have := gR_pos X; unfold sv; positivity

theorem sv_lt_g : sv X < gR X := by
  have := gR_pos X; have := X.hθ3; unfold sv; nlinarith

theorem rv_pos : 0 < rv X := by
  have := a_pos X; have := X.hθ3; unfold rv; nlinarith

/-- `r < s`, from `3a/(2a+m) < θ`. -/
theorem rv_lt_sv : rv X < sv X := by
  have h := X.hθ2
  have ha := a_pos X
  have hm := am X
  have hpos : (0 : ℝ) < 2 * X.a + X.m := by linarith
  rw [div_lt_iff₀ hpos] at h
  unfold rv sv gR; nlinarith

/-- `m < 3s`, from `m/(a+m) < θ`. -/
theorem m_lt_3sv : (X.m : ℝ) < 3 * sv X := by
  have h := X.hθ1
  have hg := gR_pos X
  rw [div_lt_iff₀ (by unfold gR at hg; linarith)] at h
  unfold sv gR at *; nlinarith

theorem cEv_pos : 0 < cEv X := by
  have := sv_pos X; have := am X; have := a_pos X
  unfold cEv; apply lt_min <;> linarith

theorem cEv_le_m : cEv X ≤ X.m := min_le_left _ _
theorem cEv_le_2s : cEv X ≤ 2 * sv X := min_le_right _ _
theorem cEv_gt : (X.m : ℝ) - sv X < cEv X := by
  have := sv_pos X; have := m_lt_3sv X
  unfold cEv; apply lt_min <;> linarith
theorem rv_lt_cEv : rv X < cEv X := by
  have := rv_lt_sv X; have := sv_pos X; have := am X
  have : rv X < X.a := by have := a_pos X; have := θ_pos X; unfold rv; nlinarith
  unfold cEv; apply lt_min <;> linarith

def I : Instance (NV X) (Fin 6) where
  budget := bud X
  approvals := appr X
  cost := cst X
  n_pos := by have := X.ha; unfold NV; omega
  budget_pos := by
    have := sv_pos X; have := rv_pos X; have := sv_lt_g X; have := gR_pos X
    have : 0 < 1 - sv X / gR X := by rw [sub_pos, div_lt_one (gR_pos X)]; exact sv_lt_g X
    unfold bud BG; positivity
  cost_pos := fun p => by
    have := sv_pos X; have := rv_pos X; have := cEv_pos X
    unfold cst; split_ifs <;> assumption
  support_nonempty := fun p => by
    have := X.ha; have := X.ham
    by_cases h : p.val = 2
    · exact ⟨⟨X.a + X.m, by unfold NV; omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by unfold NV; omega⟩, by simp [appr]; omega⟩

theorem mem_appr (i : Fin (NV X)) (p : Fin 6) :
    p ∈ (I X).approvals i ↔
      ((i.val < X.a ∧ p.val ≠ 2) ∨ (X.a ≤ i.val ∧ i.val < X.a + X.m ∧ p.val = 0) ∨
        (X.a + X.m ≤ i.val ∧ i.val < X.a + 2 * X.m ∧ 2 ≤ p.val)) := by
  simp [I, appr]

theorem mem_supp (p : Fin 6) (i : Fin (NV X)) :
    i ∈ supporters (I X) p ↔
      ((i.val < X.a ∧ p.val ≠ 2) ∨ (X.a ≤ i.val ∧ i.val < X.a + X.m ∧ p.val = 0) ∨
        (X.a + X.m ≤ i.val ∧ i.val < X.a + 2 * X.m ∧ 2 ≤ p.val)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr X i p

def Jset : Finset (Fin (NV X)) := Finset.univ.filter fun i => i.val < X.a
def Mset : Finset (Fin (NV X)) :=
  Finset.univ.filter fun i => X.a + X.m ≤ i.val ∧ i.val < X.a + 2 * X.m
def Gset : Finset (Fin (NV X)) := Finset.univ.filter fun i => i.val < X.a + X.m
def Hset : Finset (Fin (NV X)) :=
  Finset.univ.filter fun i => i.val < X.a ∨ (X.a + X.m ≤ i.val ∧ i.val < X.a + 2 * X.m)

def pre : Finset (Fin 6) := {0, 1}
def fin3 : Finset (Fin 6) := {0, 1, 2}
def Tset : Finset (Fin 6) := {3, 4, 5}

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

theorem card_J : (Jset X).card = X.a := card_filter_lt _ _ (by unfold NV; omega)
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

theorem card_M : (Mset X).card = X.m := by
  rw [Mset, card_filter_Ico _ _ _ (by unfold NV; omega)]; omega
theorem card_G : (Gset X).card = X.a + X.m := card_filter_lt _ _ (by unfold NV; omega)

theorem H_eq : Hset X = Jset X ∪ Mset X := by
  ext i; simp only [Hset, Jset, Mset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
theorem JM_disj : Disjoint (Jset X) (Mset X) := by
  rw [Finset.disjoint_left]; intro i h1 h2
  simp only [Jset, Mset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
theorem card_H : (Hset X).card = X.a + X.m := by
  rw [H_eq, Finset.card_union_of_disjoint (JM_disj X), card_J, card_M]

theorem supp_F : supporters (I X) 0 = Gset X := by
  ext i; rw [mem_supp]; simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (0 : Fin 6).val = 0 := rfl
  rw [this]; omega
theorem supp_q : supporters (I X) 1 = Jset X := by
  ext i; rw [mem_supp]; simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (1 : Fin 6).val = 1 := rfl
  rw [this]; omega
theorem supp_E : supporters (I X) 2 = Mset X := by
  ext i; rw [mem_supp]; simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
  have : (2 : Fin 6).val = 2 := rfl
  rw [this]; omega
theorem supp_p (p : Fin 6) (hp : 3 ≤ p.val) : supporters (I X) p = Hset X := by
  ext i; rw [mem_supp]; simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem cost_eq (p : Fin 6) : (I X).cost p = cst X p := rfl
theorem cF : (I X).cost 0 = sv X := by simp [cost_eq, cst]
theorem cq : (I X).cost 1 = rv X := by simp [cost_eq, cst]
theorem cE : (I X).cost 2 = cEv X := by
  rw [cost_eq, cst]; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
theorem cP (p : Fin 6) (hp : 3 ≤ p.val) : (I X).cost p = sv X := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem cost_cases (p : Fin 6) : p = 0 ∨ p = 1 ∨ p = 2 ∨ 3 ≤ p.val := by
  rcases p with ⟨v, hv⟩
  interval_cases v <;> simp [Fin.ext_iff]

theorem card_supp_le (p : Fin 6) : (supporters (I X) p).card ≤ X.a + X.m := by
  rcases cost_cases p with rfl | rfl | rfl | hp
  · rw [supp_F, card_G]
  · rw [supp_q, card_J]; omega
  · rw [supp_E, card_M]; omega
  · rw [supp_p X p hp, card_H]

theorem costSet_pre : costSet (I X) pre = BG X := by
  simp only [costSet, pre]
  rw [Finset.sum_pair (by decide), cF, cq, BG]

/-! ### Greedy. -/

theorem greedy : IsGreedyOutcome (I X) .standard (BG X) ∅ pre := by
  have hr := rv_pos X
  refine GreedyRun.step_standard _ _ 0 rfl
    ⟨⟨Finset.notMem_empty _, by simp [costSet, cF, BG]; linarith⟩,
      fun q _ => by rw [supp_F, card_G]; exact card_supp_le X q⟩ ?_
  have hS : insert (0 : Fin 6) (∅ : Finset (Fin 6)) = {0} := by simp
  rw [hS]
  refine GreedyRun.step_standard _ _ 1 rfl
    ⟨⟨by decide, by simp [costSet, cF, cq, BG]⟩, fun q hq => ?_⟩ ?_
  · obtain ⟨hq1, hq2⟩ := hq
    simp only [costSet, Finset.sum_singleton, cF, BG] at hq2
    rcases cost_cases q with rfl | rfl | rfl | hp
    · exact absurd (Finset.mem_singleton_self _) hq1
    · exact le_rfl
    · rw [cE] at hq2; have := rv_lt_cEv X; linarith
    · rw [cP X q hp] at hq2; have := rv_lt_sv X; have := sv_pos X; linarith
  · have h1 : insert (1 : Fin 6) {0} = pre := by decide
    rw [h1]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    have := (I X).cost_pos p
    linarith

/-! ### Equal-Split and rebalancing. -/

theorem sum_three (N a b : ℕ) (h1 : a ≤ b) (h2 : b ≤ N) (x y z : ℝ) :
    ∑ i : Fin N, (if i.val < a then x else if i.val < b then y else z) =
      (a : ℝ) * x + ((b : ℝ) - a) * y + ((N : ℝ) - b) * z := by
  have hf := Fin.sum_univ_eq_sum_range (fun j => if j < a then x else if j < b then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ a by omega)
    (show a ≤ N by omega), ← Finset.sum_Ico_consecutive _ h1 h2]
  have e1 : ∑ j ∈ Finset.Ico 0 a, (if j < a then x else if j < b then y else z) =
      (a : ℝ) * x := by
    rw [Finset.sum_congr rfl (g := fun _ => x) (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [if_pos hj.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; simp
  have e2 : ∑ j ∈ Finset.Ico a b, (if j < a then x else if j < b then y else z) =
      ((b : ℝ) - a) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [if_neg (by omega), if_pos hj.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]
  have e3 : ∑ j ∈ Finset.Ico b N, (if j < a then x else if j < b then y else z) =
      ((N : ℝ) - b) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun j hj => by
      rw [Finset.mem_Ico] at hj; rw [if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2]
  rw [e1, e2, e3]; ring

def πv (i : Fin (NV X)) : ℝ :=
  if i.val < X.a then 1 else if i.val < X.a + X.m then sv X / gR X else 0

theorem g_cast : (((X.a + X.m : ℕ)) : ℝ) = gR X := by unfold gR; push_cast; ring

theorem es_val : equalSplitPayment (I X) pre = πv X := by
  funext i
  have hg := gR_pos X
  have ha := a_pos X
  unfold equalSplitPayment πv
  by_cases h1 : i.val < X.a
  · have : pre ∩ (I X).approvals i = pre := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      constructor
      · exact fun h => h.1
      · intro h; refine ⟨h, ?_⟩; rcases h with rfl | rfl <;> simp <;> omega
    rw [this, if_pos h1, pre, Finset.sum_pair (by decide), supp_F, card_G, supp_q, card_J, cF, cq,
      g_cast, rv]
    unfold sv
    field_simp
    ring
  by_cases h2 : i.val < X.a + X.m
  · have : pre ∩ (I X).approvals i = {0} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      constructor
      · rintro ⟨h | h, _⟩
        · exact h
        · subst h; omega
      · rintro rfl; refine ⟨Or.inl rfl, ?_⟩; simp; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_singleton, supp_F, card_G, cF, g_cast]
  · have : pre ∩ (I X).approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]
      rintro (rfl | rfl) <;> simp <;> omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_empty]

def bv (i : Fin (NV X)) : ℝ :=
  if i.val < X.a then 0 else if i.val < X.a + X.m then 1 - sv X / gR X else 1

def αA : ℝ := ((X.m : ℝ) * (1 - sv X / gR X) + X.m + X.z) / bud X
def αE : ℝ := 1 * (NV X : ℝ) / bud X

theorem NV_cast : ((NV X : ℕ) : ℝ) = (X.a : ℝ) + 2 * X.m + X.z := by unfold NV; push_cast; ring

theorem sum_bv : ∑ i, bv X i = (X.m : ℝ) * (1 - sv X / gR X) + X.m + X.z := by
  unfold bv
  rw [sum_three (NV X) X.a (X.a + X.m) (by omega) (by unfold NV; omega), NV_cast]
  push_cast; ring

theorem sum_πv : ∑ i, πv X i = BG X := by
  unfold πv
  rw [sum_three (NV X) X.a (X.a + X.m) (by omega) (by unfold NV; omega), NV_cast]
  have hg := gR_pos X
  unfold BG rv
  push_cast
  have : (X.m : ℝ) * (sv X / gR X) = sv X - X.a * (sv X / gR X) := by
    unfold gR at *; field_simp; ring
  unfold sv at *
  field_simp
  unfold gR
  ring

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

theorem endow (i : Fin (NV X)) : equalSplitPayment (I X) pre i + bv X i = 1 := by
  rw [es_val]; unfold πv bv; split_ifs <;> ring

theorem one_sub_pos : 0 < 1 - sv X / gR X := by
  rw [sub_pos, div_lt_one (gR_pos X)]; exact sv_lt_g X

theorem profile : IsPreallocationProfile (I X) pre (αA X) (equalSplitPayment (I X) pre) (bv X) := by
  have h1 := one_sub_pos X
  have hb := (I X).budget_pos
  have hs := sv_pos X
  have hg := gR_pos X
  refine ⟨by unfold αA; exact div_nonneg (by positivity) hb.le, ⟨fun i => ?_, ?_⟩, ?_⟩
  · rw [es_val]; unfold πv; split_ifs <;> first | exact div_nonneg hs.le hg.le | norm_num
  · rw [es_val, sum_πv, costSet_pre]
  · apply rebalanced_of_const (I X) (αA X) 1
    · intro i; unfold bv; split_ifs <;> first | linarith | norm_num
    · rw [sum_bv, αA]; show _ = _ / bud X * bud X
      rw [div_mul_cancel₀ _ (show bud X ≠ 0 from hb.ne')]
    · exact endow X

theorem minshare : IsMinimumVoterBudgetShare (I X) (equalSplitPayment (I X) pre) (bv X) (αE X) :=
  ⟨1, ⟨fun i => (endow X i).ge, ⟨⟨0, (I X).n_pos⟩, endow X _⟩⟩, rfl⟩

/-! ### MES. -/

theorem bv_M (i : Fin (NV X)) (hi : i ∈ Mset X) : bv X i = 1 := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_neg (by omega)]

def s0 : MESState (NV X) (Fin 6) := ⟨pre, bv X⟩

def r1 (i : Fin (NV X)) : ℝ :=
  if i.val < X.a then 0 else if i.val < X.a + X.m then 1 - sv X / gR X
  else if i.val < X.a + 2 * X.m then 1 - cEv X / X.m else 1

def s1 : MESState (NV X) (Fin 6) := ⟨fin3, r1 X⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset X, c = (X.m : ℝ) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]

theorem m_pos : (0 : ℝ) < X.m := by have := am X; have := a_pos X; linarith

theorem rhoE : 1 / (X.m : ℝ) * cEv X = cEv X / X.m := by ring

theorem cE_div_le : cEv X / X.m ≤ 1 := by
  rw [div_le_one (m_pos X)]; exact cEv_le_m X

theorem rate_E : MESRate (I X) (I X).cost (s0 X) 2 (1 / (X.m : ℝ)) := by
  have hm := m_pos X
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => cEv X / X.m) (fun i hi => by
    rw [bv_M X i hi, cE, rhoE, min_eq_right (cE_div_le X)]), sum_M_const, cE]
  field_simp

theorem rate_E_ge (σ : ℝ) (h : MESRate (I X) (I X).cost (s0 X) 2 σ) : 1 / (X.m : ℝ) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset X, min ((s0 X).remaining i) (σ * (I X).cost 2) ≤
      ∑ _i ∈ Mset X, σ * (I X).cost 2 := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const] at hle
  have hc := (I X).cost_pos 2
  have hm := m_pos X
  rw [div_le_iff₀ hm]
  have : (I X).cost 2 * 1 ≤ (I X).cost 2 * (σ * X.m) := by nlinarith
  have := le_of_mul_le_mul_left this hc
  linarith

theorem rate_p_ge (p : Fin 6) (hp : 3 ≤ p.val) (σ : ℝ) (h : MESRate (I X) (I X).cost (s0 X) p σ) :
    1 / (X.m : ℝ) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p X p hp, H_eq, Finset.sum_union (JM_disj X), cP X p hp] at hsum
  have h0 : ∑ i ∈ Jset X, min ((s0 X).remaining i) (σ * sv X) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [s0, bv, if_pos hi]
    exact min_le_left _ _
  have hle : ∑ i ∈ Mset X, min ((s0 X).remaining i) (σ * sv X) ≤ ∑ _i ∈ Mset X, σ * sv X :=
    Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hs := sv_pos X
  have hm := m_pos X
  rw [div_le_iff₀ hm]
  have : sv X * 1 ≤ sv X * (σ * X.m) := by nlinarith
  have := le_of_mul_le_mul_left this hs
  linarith

theorem funds_E : SupporterFunds (I X) (s0 X) 2 = X.m := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) (fun i hi => bv_M X i hi), sum_M_const]
  ring

theorem select1 : MESSelects (I X) (I X).cost (s0 X) 2 (1 / (X.m : ℝ)) := by
  refine ⟨⟨by simp [s0, pre], by rw [funds_E, cE]; exact cEv_le_m X⟩,
    ⟨rate_E X, fun σ h => rate_E_ge X σ h⟩, fun q σ hq hσ => ?_⟩
  have hq1 := hq.1
  simp only [s0] at hq1
  rcases cost_cases q with rfl | rfl | rfl | hp
  · exact absurd (by decide) hq1
  · exact absurd (by decide) hq1
  · exact rate_E_ge X σ hσ.1
  · exact rate_p_ge X q hp σ hσ.1

theorem next1 : s1 X = mesNext (I X) (I X).cost (s0 X) 2 (1 / (X.m : ℝ)) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨by decide, ?_⟩
  funext i
  rw [supp_E]
  by_cases hi : i ∈ Mset X
  · rw [if_pos hi, bv_M X i hi, cE, rhoE, min_eq_right (cE_div_le X)]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]
  · rw [if_neg hi]
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    unfold r1 bv
    split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I X) (s1 X) := by
  intro p hp
  have hp3 : 3 ≤ p.val := by
    simp only [s1, fin3] at hp
    rcases cost_cases p with rfl | rfl | rfl | h
    · exact absurd (by decide) hp
    · exact absurd (by decide) hp
    · exact absurd (by decide) hp
    · exact h
  unfold SupporterFunds
  rw [supp_p X p hp3, cP X p hp3, H_eq, Finset.sum_union (JM_disj X)]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [r1, if_pos hi]),
    Finset.sum_congr rfl (g := fun _ => 1 - cEv X / X.m) (fun i hi => by
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [r1]; rw [if_neg (by omega), if_neg (by omega), if_pos hi.2]), sum_M_const]
  have hm := m_pos X
  have := cEv_gt X
  have : (X.m : ℝ) * (1 - cEv X / X.m) = X.m - cEv X := by field_simp
  linarith

theorem mes : IsCostMESOutcome (I X) pre (bv X) fin3 :=
  ⟨s1 X, MESRun.step (s0 X) (s1 X) (s1 X) 2 _ (select1 X) (next1 X) (MESRun.refl _),
    terminal X, rfl⟩

/-! ### The violation. -/

theorem costT : costSet (I X) Tset = 3 * sv X := by
  simp only [costSet, Tset]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), cP X 3 (by decide),
    cP X 4 (by decide), cP X 5 (by decide)]
  ring

theorem hT : Tset ⊆ commonApproved (I X) (Hset X) := by
  intro p hp
  have hp3 : 3 ≤ p.val := by
    simp only [Tset, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  rw [commonApproved, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [mem_appr]; omega

theorem sat_H (i : Fin (NV X)) (hi : i ∈ Hset X) : costSatisfaction (I X) i fin3 ≤ 2 * sv X := by
  simp only [Hset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < X.a
  · have : fin3 ∩ (I X).approvals i = pre := by
      ext p; simp only [Finset.mem_inter, pre, fin3, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      rcases cost_cases p with rfl | rfl | rfl | hp
      · simp; omega
      · simp; omega
      · simp; try omega
      · constructor
        · rintro ⟨h, _⟩; rcases h with rfl | rfl | rfl <;> simp at hp
        · rintro (rfl | rfl) <;> simp at hp
    rw [this, costSet_pre, BG]; have := rv_lt_sv X; linarith
  · have : fin3 ∩ (I X).approvals i = {2} := by
      ext p; simp only [Finset.mem_inter, fin3, Finset.mem_insert, Finset.mem_singleton]
      rw [mem_appr]
      rcases cost_cases p with rfl | rfl | rfl | hp
      · simp; omega
      · simp; omega
      · simp; omega
      · constructor
        · rintro ⟨h, _⟩; rcases h with rfl | rfl | rfl <;> simp at hp
        · rintro rfl; simp at hp
    rw [this, costSet, Finset.sum_singleton, cE]; exact cEv_le_2s X

/-! ### Large-project tie-breaking and the available share. -/

theorem sv_lt_m : sv X < X.m := by
  have := X.hθ3; have := am X; have := a_pos X; have := θ_pos X
  unfold sv gR; nlinarith

theorem afford_F (q : Fin 6) (hq : AffordableAt (I X) (BG X) {0} q) : q = 1 := by
  obtain ⟨hq1, hq2⟩ := hq
  simp only [costSet, Finset.sum_singleton, cF, BG] at hq2
  rcases cost_cases q with rfl | rfl | rfl | hp
  · exact absurd (Finset.mem_singleton_self _) hq1
  · rfl
  · rw [cE] at hq2; have := rv_lt_cEv X; linarith
  · rw [cP X q hp] at hq2; have := rv_lt_sv X; have := sv_pos X; linarith

theorem greedyL : IsLargeTieGreedyOutcome (I X) (BG X) ∅ pre := by
  have hr := rv_pos X
  have hFaff : AffordableAt (I X) (BG X) ∅ 0 :=
    ⟨Finset.notMem_empty _, by simp [costSet, cF, BG]; linarith⟩
  refine LargeTieGreedyRun.step _ _ 0
    ⟨⟨hFaff, fun q _ => by rw [supp_F, card_G]; exact card_supp_le X q⟩, fun q hq => ?_⟩ ?_
  · have hcard := hq.2 0 hFaff
    rw [supp_F, card_G] at hcard
    rcases cost_cases q with rfl | rfl | rfl | hp
    · exact le_rfl
    · rw [supp_q, card_J] at hcard; have := X.ha; have := X.ham; omega
    · rw [supp_E, card_M] at hcard; have := X.ha; omega
    · rw [cP X q hp, cF]
  have hS : insert (0 : Fin 6) (∅ : Finset (Fin 6)) = {0} := by simp
  have hqaff : AffordableAt (I X) (BG X) {0} 1 := ⟨by decide, by simp [costSet, cF, cq, BG]⟩
  rw [hS]
  refine LargeTieGreedyRun.step _ _ 1
    ⟨⟨hqaff, fun q hq => by rw [afford_F X q hq]⟩, fun q hq => by rw [afford_F X q hq.1]⟩ ?_
  have h1 : insert (1 : Fin 6) {0} = pre := by decide
  rw [h1]
  apply LargeTieGreedyRun.stop
  intro p _
  rw [costSet_pre]
  have := (I X).cost_pos p
  linarith

theorem select1L : MESSelectsLarge (I X) (I X).cost (s0 X) 2 (1 / (X.m : ℝ)) := by
  refine ⟨select1 X, fun q σ hq _ _ => ?_⟩
  have hq1 := hq.1
  simp only [s0] at hq1
  rcases cost_cases q with rfl | rfl | rfl | hp
  · exact absurd (by decide) hq1
  · exact absurd (by decide) hq1
  · exact le_rfl
  · rw [cP X q hp, cE]; unfold cEv; apply le_min
    · exact (sv_lt_m X).le
    · have := sv_pos X; linarith

theorem mesL : IsLargeTieMESOutcome (I X) (I X).cost pre (bv X) fin3 :=
  ⟨s1 X, LargeTieMESRun.step (s0 X) (s1 X) (s1 X) 2 _ (select1L X) (next1 X)
    (LargeTieMESRun.refl _), terminal X, rfl⟩

theorem αA_mul : αA X * (I X).budget = (X.m : ℝ) * (1 - sv X / gR X) + X.m + X.z := by
  have hb := (I X).budget_pos
  show _ / bud X * bud X = _
  rw [div_mul_cancel₀ _ (show bud X ≠ 0 from hb.ne')]

theorem violationA : ¬ EJRk (I X) (X.θa * αA X) 1 fin3 := by
  intro h
  have hθ := θ_pos X
  have h1s := one_sub_pos X
  have hcoh : IsCohesive (I X) (X.θa * αA X) (Hset X) Tset := by
    refine ⟨⟨⟨0, (I X).n_pos⟩, by simp [Hset]; have := X.ha; omega⟩, hT X, ?_⟩
    rw [costT, card_H, g_cast, mul_assoc X.θa, mul_comm (αA X), mul_assoc, mul_assoc, αA_mul,
      NV_cast]
    have hN : (0 : ℝ) < (X.a : ℝ) + 2 * X.m + X.z := by
      have := a_pos X; have := m_pos X; positivity
    rw [le_div_iff₀ hN]
    have hz := X.hz
    have hθa := X.hθa
    have hg := gR_pos X
    have hz0 : (0 : ℝ) ≤ X.z := Nat.cast_nonneg _
    have hm := m_pos X
    have key : X.θ * ((X.a : ℝ) + 2 * X.m + X.z) ≤ X.θa * (X.m + X.z) := by nlinarith
    have h2 : 0 ≤ X.θa * gR X * (X.m * (1 - sv X / gR X)) := by
      have : 0 < X.θa := by linarith
      positivity
    rw [show 3 * sv X = X.θ * gR X by unfold sv; ring]
    have h3 := mul_le_mul_of_nonneg_left key hg.le
    nlinarith
  rcases h _ _ hcoh with h1 | ⟨i, hi, Q, hQs, hQk, hlt⟩
  · have hint : Tset ∩ fin3 = ∅ := by decide
    have hc : Tset.card = 3 := by decide
    rw [hint, hc] at h1
    simp at h1
  · have hQc : costSet (I X) Q ≤ sv X := by
      have hle : ∀ p ∈ Q, (I X).cost p = sv X := by
        intro p hp
        have := hQs hp
        rw [Finset.mem_sdiff] at this
        have hp3 : 3 ≤ p.val := by
          rcases cost_cases p with rfl | rfl | rfl | h
          · exact absurd (by decide) this.2
          · exact absurd (by decide) this.2
          · exact absurd (by decide) this.2
          · exact h
        exact cP X p hp3
      unfold costSet
      rw [Finset.sum_congr rfl hle, Finset.sum_const, nsmul_eq_mul]
      have : (Q.card : ℝ) ≤ 1 := by exact_mod_cast hQk
      have := sv_pos X
      nlinarith
    rw [costT] at hlt
    have := sat_H X i hi
    linarith

end E1A

end MixedPB

open MixedPB in
theorem solution (θ : ℝ) (hθ : (5 - Real.sqrt 13) / 2 < θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I (θ * α) 1 Pstar := by
  have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs34 : (17 / 5 : ℝ) < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs13' : Real.sqrt 13 < 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set θ' := ((5 - Real.sqrt 13) / 2 + min θ (4 / 5)) / 2 with hθ'
  have hmin : (5 - Real.sqrt 13) / 2 < min θ (4 / 5) := lt_min hθ (by linarith)
  have hθ'gt : (5 - Real.sqrt 13) / 2 < θ' := by rw [hθ']; linarith
  have hθ'lt : θ' < min θ (4 / 5) := by rw [hθ']; linarith
  have hθ'le : θ' ≤ 4 / 5 := le_trans hθ'lt.le (min_le_right _ _)
  have hθ'θ : θ' < θ := lt_of_lt_of_le hθ'lt (min_le_left _ _)
  have hθ'pos : 0 < θ' := by linarith
  have hquad : θ' ^ 2 - 5 * θ' + 3 < 0 := by nlinarith
  have hint : 3 / θ' - 2 < θ' / (1 - θ') := by
    have h1 : 0 < 1 - θ' := by linarith
    rw [div_sub' (by positivity), div_lt_div_iff₀ hθ'pos h1]
    nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hint
  have hq1' : (1 : ℝ) < q := by
    have : (7 : ℝ) / 4 ≤ 3 / θ' - 2 := by
      rw [le_sub_iff_add_le, le_div_iff₀ hθ'pos]; nlinarith
    linarith
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by linarith : (0 : ℝ) < q)
  set a := q.den with ha
  set m := q.num.natAbs with hm
  have hnum : (0 : ℤ) < q.num := Rat.num_pos.mpr hqpos
  have hqam : (q : ℝ) = (m : ℝ) / a := by
    have : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [this, hm, ha]
    congr 1
    have h' : ((q.num.natAbs : ℕ) : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    exact h'.symm
  have haR : (0 : ℝ) < a := by rw [ha]; exact_mod_cast q.den_pos
  have hmR : (a : ℝ) < m := by
    have := hq1'; rw [hqam, lt_div_iff₀ haR] at this; linarith
  have X1 : (m : ℝ) / (a + m) < θ' := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 0 < 1 - θ' := by linarith
    have := hq2; rw [hqam, div_lt_div_iff₀ haR h1] at this; nlinarith
  have X2 : 3 * (a : ℝ) / (2 * a + m) < θ' := by
    rw [div_lt_iff₀ (by positivity)]
    have := hq1; rw [hqam, lt_div_iff₀ haR, sub_mul, div_mul_eq_mul_div,
      div_sub' (by positivity)] at this
    rw [div_lt_iff₀ hθ'pos] at this
    nlinarith
  have hgap : 0 < θ - θ' := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ, θ' * ((a : ℝ) + 2 * m) ≤ (z : ℝ) * (θ - θ') := by
    refine ⟨⌈θ' * ((a : ℝ) + 2 * m) / (θ - θ')⌉₊, ?_⟩
    have := Nat.le_ceil (θ' * ((a : ℝ) + 2 * m) / (θ - θ'))
    rwa [div_le_iff₀ hgap] at this
  let X : E1A.Par := ⟨a, m, θ', by rw [ha]; exact q.den_pos, by exact_mod_cast hmR, X1, X2,
    hθ'le, z, θ, hθ'θ.le, hz⟩
  have hr := E1A.rv_pos X
  have hs := E1A.sv_pos X
  have h1s := E1A.one_sub_pos X
  have hBG : 0 < E1A.BG X := by unfold E1A.BG; linarith
  have hBGle : E1A.BG X ≤ E1A.bud X := by
    unfold E1A.bud
    have : (0 : ℝ) ≤ (X.m : ℝ) * (1 - E1A.sv X / E1A.gR X) + X.m + X.z := by positivity
    linarith
  refine ⟨E1A.NV X, 6, E1A.I X, E1A.BG X, E1A.bud X, E1A.αA X, E1A.pre, E1A.fin3,
    equalSplitPayment (E1A.I X) E1A.pre, E1A.bv X, hBG, hBGle, E1A.greedyL X,
    ⟨(E1A.I X).budget_pos, le_rfl, by rw [E1A.costSet_pre]; exact hBGle⟩, ?_, rfl,
    E1A.profile X, E1A.mesL X, E1A.violationA X⟩
  rw [E1A.costSet_pre, E1A.αA_mul]
  unfold E1A.bud; ring
