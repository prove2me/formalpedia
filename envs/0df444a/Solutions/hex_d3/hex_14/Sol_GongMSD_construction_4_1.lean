-- Prove2me | solution 1 for GongMSD.construction_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:15:26.309166+00:00
-- url     : https://prove2.me/submissions/94d33693-27f1-46d6-af32-18e6131d01b8

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

open GongMSD

namespace A19C41

abbrev Pt := Fin 6 → ZMod 2

/-- the 64 points of `F_2^6`, `x_0` most significant -/
def pt (k : Fin 64) : Pt := fun i => if (k.val / 2 ^ (5 - i.val)) % 2 = 1 then 1 else 0

theorem pt_inj : Function.Injective pt := by decide

theorem pt_bij : Function.Bijective pt :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨pt_inj, by simp⟩

theorem sum_pt {M : Type*} [AddCommMonoid M] (f : Pt → M) : ∑ x, f x = ∑ k : Fin 64, f (pt k) :=
  (pt_bij.sum_comp f).symm

/-- dual functions: `Σ_x g_b(x) d_a(x) = δ_{ab}` -/
def dual (a : Fin 22) (x : Pt) : ZMod 2 :=
  if h : a.val < 15 then
    (if ∀ k, k ≠ (rmPairs ⟨a.val, h⟩).1 → k ≠ (rmPairs ⟨a.val, h⟩).2 → x k = 0 then 1 else 0)
  else if a.val = 15 then (if ∀ k, x k = 0 then 1 else 0)
  else (if ∀ k : Fin 6, k.val + 16 ≠ a.val → x k = 0 then 1 else 0)

set_option maxRecDepth 100000 in
theorem dual_model : ∀ a b : Fin 22,
    ∑ k : Fin 64, mat41 b (pt k) * dual a (pt k) = if b = a then 1 else 0 := by
  decide +kernel

theorem xgen : IsXGenerator mat41 15 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have hpt : ∀ x : Pt, ∑ b, c b * mat41 b x = 0 := by
    intro x
    have := congrFun hc x
    simpa [Finset.sum_apply] using this
  have : ∑ x : Pt, (∑ b, c b * mat41 b x) * dual a x = 0 := by simp [hpt]
  rw [← this, sum_pt]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have e : ∀ b, ∑ k : Fin 64, c b * mat41 b (pt k) * dual a (pt k) = if b = a then c b else 0 := by
    intro b
    have := dual_model a b
    simp only [mul_assoc, ← Finset.mul_sum, this]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]


/-! ### Distances -/

theorem orth_span {F : Type*} [Field F] {ι : Type*} [Fintype ι] (v : ι → F) (S : Set (ι → F)) :
    IsOrthTo v (Submodule.span F S) ↔ ∀ w ∈ S, v ⬝ᵥ w = 0 := by
  constructor
  · intro h w hw; exact h w (Submodule.subset_span hw)
  · intro h w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem zmod2_ne (b : ZMod 2) (h : b ≠ 0) : b = 1 := by
  revert b h; decide

theorem low_z (v : Pt → ZMod 2) (hS : IsOrthTo v (stabSpace mat41 15))
    (hL : ¬ IsOrthTo v (rowSpace mat41)) : 4 ≤ hammingNorm v := by
  have h1 : ∑ x, v x = 0 := by
    have := hS (mat41 15) (Submodule.subset_span ⟨15, by decide, rfl⟩)
    simpa [dotProduct, mat41] using this
  have hk : ∀ k : Fin 6, ∑ x, v x * x k = 0 := by
    intro k
    have := hS (mat41 ⟨k.val + 16, by omega⟩) (Submodule.subset_span ⟨_, by simp, rfl⟩)
    have e : mat41 ⟨k.val + 16, by omega⟩ = fun x => x k := by
      funext x; simp [mat41]
    rw [e] at this
    simpa [dotProduct] using this
  by_contra hlt
  push Not at hlt
  set s := Finset.univ.filter (fun x => v x ≠ 0) with hs
  have hcard : s.card ≤ 3 := by
    have : hammingNorm v = s.card := by rw [hammingNorm]
    omega
  have hsum : ∀ f : Pt → ZMod 2, ∑ x, v x * f x = ∑ x ∈ s, f x := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => v x ≠ 0)]
    have e1 : ∑ x ∈ Finset.univ.filter (fun x => ¬ v x ≠ 0), v x * f x = 0 :=
      Finset.sum_eq_zero fun x hx => by
        simp only [Finset.mem_filter, not_not] at hx; rw [hx.2, zero_mul]
    rw [e1, add_zero]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [hs, Finset.mem_filter] at hx
    rw [zmod2_ne _ hx.2, one_mul]
  have hv0 : v = 0 := by
    interval_cases hc : s.card
    · funext x
      simp only [Pi.zero_apply]
      by_contra hx
      have : x ∈ s := by simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
      rw [Finset.card_eq_zero.mp hc] at this; simp at this
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
      have := hsum (fun _ => 1)
      simp only [mul_one, hp, Finset.sum_singleton] at this
      rw [h1] at this; exact absurd this.symm one_ne_zero
    · obtain ⟨p, q, hpq, hpq'⟩ := Finset.card_eq_two.mp hc
      exfalso; apply hpq
      funext k
      have := hsum (fun x => x k)
      rw [hk k, hpq', Finset.sum_pair hpq] at this
      have e : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide
      exact e _ _ this
    · obtain ⟨p, q, r, hpq, hpr, hqr, hpqr⟩ := Finset.card_eq_three.mp hc
      have := hsum (fun _ => 1)
      simp only [mul_one] at this
      rw [h1, hpqr, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr] at this
      exact absurd this (by decide)
  apply hL
  rw [hv0]; intro w _; simp

theorem dual_orth (a b : Fin 22) : dual a ⬝ᵥ mat41 b = if b = a then 1 else 0 := by
  unfold dotProduct
  rw [sum_pt, ← dual_model a b]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem dual0_weight : hammingNorm (dual 0) = 4 := by
  unfold hammingNorm
  decide

theorem zdist : zDistance mat41 15 = 4 := by
  unfold zDistance zDistanceOf
  apply le_antisymm
  · refine iInf_le_of_le (dual 0) (iInf_le_of_le ?_ (iInf_le_of_le ?_ ?_))
    · unfold stabSpace; rw [orth_span]; rintro _ ⟨b, hb, rfl⟩
      rw [dual_orth, if_neg]; intro h; subst h; simp at hb
    · intro h
      have := h (mat41 0) (Submodule.subset_span ⟨0, rfl⟩)
      rw [dual_orth, if_pos rfl] at this
      exact one_ne_zero this
    · rw [dual0_weight]; rfl
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast low_z w a b

/-- the fibre over `y` in the coordinates `(i, j)` of the logical row `a` -/
def fpt (a : Fin 22) (h : a.val < 15) (y : Pt) (s t : ZMod 2) : Pt :=
  Function.update (Function.update y (rmPairs ⟨a.val, h⟩).1 s) (rmPairs ⟨a.val, h⟩).2 t

set_option maxRecDepth 100000 in
theorem fiber_model : ∀ (a : Fin 22) (h : a.val < 15) (k : Fin 64),
    pt k (rmPairs ⟨a.val, h⟩).1 = 0 → pt k (rmPairs ⟨a.val, h⟩).2 = 0 → ∀ b : Fin 22,
    ∑ s : ZMod 2, ∑ t : ZMod 2, mat41 b (fpt a h (pt k) s t) = if b = a then 1 else 0 := by
  decide +kernel

theorem Ycard : ∀ (a : Fin 22) (h : a.val < 15),
    (Finset.univ.filter fun k : Fin 64 =>
      pt k (rmPairs ⟨a.val, h⟩).1 = 0 ∧ pt k (rmPairs ⟨a.val, h⟩).2 = 0).card = 16 := by
  decide

theorem rm_ne : ∀ (a : Fin 22) (h : a.val < 15), (rmPairs ⟨a.val, h⟩).1 ≠ (rmPairs ⟨a.val, h⟩).2 := by
  decide

theorem low_x (v : Pt → ZMod 2) (hv : v ∈ rowSpace mat41) (hv' : v ∉ stabSpace mat41 15) :
    16 ≤ hammingNorm v := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hv
  obtain ⟨a, ha, hca⟩ : ∃ a : Fin 22, a.val < 15 ∧ c a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hv'
    refine Submodule.sum_mem _ fun b _ => ?_
    by_cases hb : b.val < 15
    · rw [hcon b hb, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, by omega, rfl⟩)
  have hca1 := zmod2_ne _ hca
  set i := (rmPairs ⟨a.val, ha⟩).1
  set j := (rmPairs ⟨a.val, ha⟩).2
  have hfib : ∀ k : Fin 64, pt k i = 0 → pt k j = 0 → ∃ st : ZMod 2 × ZMod 2,
      (∑ b, c b • mat41 b) (fpt a ha (pt k) st.1 st.2) ≠ 0 := by
    intro k hki hkj
    by_contra hcon
    push Not at hcon
    have hsum : ∑ s : ZMod 2, ∑ t : ZMod 2, (∑ b, c b • mat41 b) (fpt a ha (pt k) s t) = 1 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have e : ∀ b, ∑ s : ZMod 2, ∑ t : ZMod 2, c b * mat41 b (fpt a ha (pt k) s t) =
          if b = a then c b else 0 := by
        intro b
        simp only [← Finset.mul_sum, fiber_model a ha k hki hkj b]
        split_ifs <;> simp
      calc ∑ s : ZMod 2, ∑ t : ZMod 2, ∑ b, c b * mat41 b (fpt a ha (pt k) s t)
          = ∑ s : ZMod 2, ∑ b, ∑ t : ZMod 2, c b * mat41 b (fpt a ha (pt k) s t) :=
            Finset.sum_congr rfl (fun s _ => Finset.sum_comm)
        _ = ∑ b, ∑ s : ZMod 2, ∑ t : ZMod 2, c b * mat41 b (fpt a ha (pt k) s t) := Finset.sum_comm
        _ = 1 := by simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true, hca1]
    have : ∑ s : ZMod 2, ∑ t : ZMod 2, (∑ b, c b • mat41 b) (fpt a ha (pt k) s t) = 0 :=
      Finset.sum_eq_zero (fun s _ => Finset.sum_eq_zero (fun t _ => hcon (s, t)))
    rw [hsum] at this; exact one_ne_zero this
  set Y := Finset.univ.filter fun k : Fin 64 => pt k i = 0 ∧ pt k j = 0 with hY
  have hfib' : ∀ k : Fin 64, ∃ st : ZMod 2 × ZMod 2, k ∈ Y →
      (∑ b, c b • mat41 b) (fpt a ha (pt k) st.1 st.2) ≠ 0 := by
    intro k
    by_cases hk : k ∈ Y
    · simp only [hY, Finset.mem_filter, Finset.mem_univ, true_and] at hk
      obtain ⟨st, hst⟩ := hfib k hk.1 hk.2
      exact ⟨st, fun _ => hst⟩
    · exact ⟨(0, 0), fun h => absurd h hk⟩
  choose st hst using hfib'
  have hmaps : ∀ k ∈ Y, fpt a ha (pt k) (st k).1 (st k).2 ∈
      Finset.univ.filter fun x => (∑ b, c b • mat41 b) x ≠ 0 := by
    intro k hk
    simpa using hst k hk
  have hinj : Set.InjOn (fun k => fpt a ha (pt k) (st k).1 (st k).2) Y := by
    intro k hk k' hk' hkk
    simp only [hY, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
    apply pt_inj
    funext l
    have := congrFun hkk l
    by_cases hli : l = i
    · rw [hli, hk.1, hk'.1]
    · by_cases hlj : l = j
      · rw [hlj, hk.2, hk'.2]
      · simpa [fpt, Function.update_of_ne hli, Function.update_of_ne hlj, i, j] using this
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [hY, Ycard a ha] at this
  exact this

theorem g0_weight : hammingNorm (mat41 0) = 16 := by
  unfold hammingNorm
  decide

theorem g0_not_stab : mat41 0 ∉ stabSpace mat41 15 := by
  intro h
  have key : ∀ w ∈ stabSpace mat41 15, dual 0 ⬝ᵥ w = 0 := by
    intro w hw
    have : IsOrthTo (dual 0) (stabSpace mat41 15) := by
      unfold stabSpace; rw [orth_span]; rintro _ ⟨b, hb, rfl⟩
      rw [dual_orth, if_neg]; intro h; subst h; simp at hb
    exact this w hw
  have := key _ h
  rw [dual_orth, if_pos rfl] at this
  exact one_ne_zero this

theorem xdist : xDistance mat41 15 = 16 := by
  unfold xDistance xDistanceOf
  apply le_antisymm
  · refine iInf_le_of_le (mat41 0) (iInf_le_of_le (Submodule.subset_span ⟨0, rfl⟩)
      (iInf_le_of_le g0_not_stab ?_))
    rw [g0_weight]; rfl
  · exact le_iInf fun w => le_iInf fun a => le_iInf fun b => by exact_mod_cast low_x w a b


/-! ### The lifted parity expansion `[⊕x] ≡ e₁ - 2e₂ + 4e₃ (mod 8)` -/

theorem lift_add (u v : ZMod 2) :
    liftBit 8 (u + v) = liftBit 8 u + liftBit 8 v - 2 * liftBit 8 u * liftBit 8 v := by
  unfold liftBit; revert u v; decide

theorem lift_mul (u v : ZMod 2) : liftBit 8 (u * v) = liftBit 8 u * liftBit 8 v := by
  unfold liftBit; revert u v; decide

theorem sum2_succ {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ZMod 8) :
    ∑ a, ∑ b, (if a < b then F a b else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if a < b then F a.castSucc b.castSucc else 0) +
        ∑ a : Fin n, F a.castSucc (Fin.last n) := by
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, if_true,
    lt_irrefl, if_false, add_zero, Finset.sum_add_distrib]
  have h1 : ∀ b : Fin n, ¬ (Fin.last n < b.castSucc) := fun b => not_lt.mpr (Fin.castSucc_lt_last b).le
  simp only [h1, if_false, Finset.sum_const_zero, add_zero]

theorem sum3_succ {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ZMod 8) :
    ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then F a b c else 0) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          (if a < b ∧ b < c then F a.castSucc b.castSucc c.castSucc else 0) +
        ∑ a : Fin n, ∑ b : Fin n, (if a < b then F a.castSucc b.castSucc (Fin.last n) else 0) := by
  have h1 : ∀ b : Fin n, ¬ (Fin.last n < b.castSucc) := fun b => not_lt.mpr (Fin.castSucc_lt_last b).le
  simp only [Fin.sum_univ_castSucc, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, and_true,
    lt_irrefl, and_false, false_and, if_false, add_zero, h1, Finset.sum_const_zero,
    Finset.sum_add_distrib]

theorem lift_sum : ∀ (n : ℕ) (x : Fin n → ZMod 2),
    liftBit 8 (∑ a, x a) = ∑ a, liftBit 8 (x a) -
      2 * ∑ a, ∑ b, (if a < b then liftBit 8 (x a) * liftBit 8 (x b) else 0) +
      4 * ∑ a, ∑ b, ∑ c, (if a < b ∧ b < c then
        liftBit 8 (x a) * liftBit 8 (x b) * liftBit 8 (x c) else 0) := by
  intro n
  induction n with
  | zero => intro x; simp [liftBit]
  | succ n ih =>
    intro x
    have h8 : (8 : ZMod 8) = 0 := by decide
    rw [Fin.sum_univ_castSucc, lift_add, ih (fun a => x a.castSucc), Fin.sum_univ_castSucc,
      sum2_succ, sum3_succ]
    set y := liftBit 8 (x (Fin.last n))
    set T1 := ∑ a : Fin n, liftBit 8 (x a.castSucc)
    set T2 := ∑ a : Fin n, ∑ b : Fin n,
      (if a < b then liftBit 8 (x a.castSucc) * liftBit 8 (x b.castSucc) else 0)
    set T3 := ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, (if a < b ∧ b < c then
      liftBit 8 (x a.castSucc) * liftBit 8 (x b.castSucc) * liftBit 8 (x c.castSucc) else 0)
    have e1 : ∑ a : Fin n, liftBit 8 (x a.castSucc) * y = T1 * y := by rw [Finset.sum_mul]
    have e2 : ∑ a : Fin n, ∑ b : Fin n,
        (if a < b then liftBit 8 (x a.castSucc) * liftBit 8 (x b.castSucc) * y else 0) = T2 * y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [e1, e2]
    linear_combination (-T3 * y) * h8

/-! ### The transversal `T` exponent of the Reed-Muller code -/

set_option maxRecDepth 100000 in
theorem W1_model : ∀ a : Fin 22, ∑ k : Fin 64, liftBit 8 (mat41 a (pt k)) = 0 := by
  unfold liftBit; decide +kernel

set_option maxRecDepth 100000 in
theorem W2_model : ∀ a b : Fin 22, a < b →
    2 * ∑ k : Fin 64, liftBit 8 (mat41 a (pt k)) * liftBit 8 (mat41 b (pt k)) = 0 := by
  unfold liftBit; decide +kernel

set_option maxRecDepth 100000 in
theorem W3_model : ∀ a b c : Fin 22, a < b → b < c →
    4 * ∑ k : Fin 64, liftBit 8 (mat41 a (pt k)) * liftBit 8 (mat41 b (pt k)) * liftBit 8 (mat41 c (pt k)) =
      if c.val < 15 ∧ ∀ k : Fin 64, mat41 a (pt k) * mat41 b (pt k) * mat41 c (pt k) = ∏ i, pt k i
      then 4 else 0 := by
  unfold liftBit; decide +kernel


def cond41 (a b c : Fin 22) : Prop := c.val < 15 ∧ ∀ x, mat41 a x * mat41 b x * mat41 c x = ∏ i, x i

instance (a b c : Fin 22) : Decidable (cond41 a b c) := by unfold cond41; infer_instance

def cond41' (a b c : Fin 22) : Prop :=
  c.val < 15 ∧ ∀ k : Fin 64, mat41 a (pt k) * mat41 b (pt k) * mat41 c (pt k) = ∏ i, pt k i

instance (a b c : Fin 22) : Decidable (cond41' a b c) := by unfold cond41'; infer_instance

theorem cond41_iff (a b c : Fin 22) : cond41 a b c ↔ cond41' a b c := by
  unfold cond41 cond41'
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun k => h2 (pt k)⟩
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun x => ?_⟩; obtain ⟨k, rfl⟩ := pt_bij.2 x; exact h2 k

theorem texp_eq (z : Fin 22 → ZMod 2) :
    tExponent (fun _ => 1) mat41 z = 4 * ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22,
      (if a < b ∧ b < c ∧ cond41 a b c then liftBit 8 (z a * z b * z c) else 0) := by
  unfold tExponent
  simp only [one_mul]
  rw [sum_pt]
  simp only [lift_sum 22, lift_mul]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  set L := fun b : ZMod 2 => liftBit 8 b with hL
  have hA : ∑ k : Fin 64, ∑ a : Fin 22, liftBit 8 (z a) * liftBit 8 (mat41 a (pt k)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.mul_sum, W1_model a, mul_zero]
  have hB : ∑ k : Fin 64, 2 * ∑ a : Fin 22, ∑ b : Fin 22,
      (if a < b then liftBit 8 (z a) * liftBit 8 (mat41 a (pt k)) *
        (liftBit 8 (z b) * liftBit 8 (mat41 b (pt k))) else 0) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hab : a < b
    · simp only [hab, if_true]
      have := W2_model a b hab
      calc ∑ k : Fin 64, 2 * (liftBit 8 (z a) * liftBit 8 (mat41 a (pt k)) *
            (liftBit 8 (z b) * liftBit 8 (mat41 b (pt k))))
          = liftBit 8 (z a) * liftBit 8 (z b) *
              (2 * ∑ k : Fin 64, liftBit 8 (mat41 a (pt k)) * liftBit 8 (mat41 b (pt k))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [this, mul_zero]
    · simp [hab]
  have hC : ∑ k : Fin 64, 4 * ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22,
      (if a < b ∧ b < c then liftBit 8 (z a) * liftBit 8 (mat41 a (pt k)) *
        (liftBit 8 (z b) * liftBit 8 (mat41 b (pt k))) *
          (liftBit 8 (z c) * liftBit 8 (mat41 c (pt k))) else 0) =
      4 * ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22,
        (if a < b ∧ b < c ∧ cond41 a b c then liftBit 8 (z a * z b * z c) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases habc : a < b ∧ b < c
    · have hW := W3_model a b c habc.1 habc.2
      calc ∑ k : Fin 64, 4 * (if a < b ∧ b < c then liftBit 8 (z a) * liftBit 8 (mat41 a (pt k)) *
            (liftBit 8 (z b) * liftBit 8 (mat41 b (pt k))) *
              (liftBit 8 (z c) * liftBit 8 (mat41 c (pt k))) else 0)
          = liftBit 8 (z a) * liftBit 8 (z b) * liftBit 8 (z c) *
              (4 * ∑ k : Fin 64, liftBit 8 (mat41 a (pt k)) * liftBit 8 (mat41 b (pt k)) *
                liftBit 8 (mat41 c (pt k))) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [if_pos habc]; ring
        _ = 4 * (if a < b ∧ b < c ∧ cond41 a b c then liftBit 8 (z a * z b * z c) else 0) := by
            rw [hW]
            have hci := cond41_iff a b c
            unfold cond41' at hci
            by_cases hc : c.val < 15 ∧ ∀ k : Fin 64, mat41 a (pt k) * mat41 b (pt k) * mat41 c (pt k) =
                ∏ i, pt k i
            · rw [if_pos hc, if_pos ⟨habc.1, habc.2, hci.mpr hc⟩, lift_mul, lift_mul]; ring
            · rw [if_neg hc, if_neg (fun h => hc (hci.mp h.2.2))]; ring
    · simp only [habc, if_false, mul_zero, Finset.sum_const_zero]
      rw [if_neg (fun h => habc ⟨h.1, h.2.1⟩), mul_zero]
  rw [hA, hB, hC]; simp only [lift_mul]; ring


theorem part4 : ImplementsUpToClifford 8 (tExponent (fun _ => 1) mat41)
    (fun z => 4 * ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22,
      if a < b ∧ b < c ∧ c.val < 15 ∧ ∀ x, mat41 a x * mat41 b x * mat41 c x = ∏ i, x i
      then liftBit 8 (z a * z b * z c) else 0) := by
  refine ⟨0, fun _ => 0, fun _ _ => 0, fun z => ?_⟩
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  rw [texp_eq]
  unfold cond41
  rw [sub_self]

def T4set : Finset (Fin 22 × Fin 22 × Fin 22) := {(0, 9, 14), (0, 10, 13), (1, 8, 12), (4, 5, 12)}

set_option maxRecDepth 100000 in
theorem T4_model : ∀ a b c : Fin 22, a < b → b < c → a.val ∉ ({2, 3, 6, 7, 11} : Finset ℕ) →
    b.val ∉ ({2, 3, 6, 7, 11} : Finset ℕ) → c.val ∉ ({2, 3, 6, 7, 11} : Finset ℕ) →
    (cond41' a b c ↔ (a, b, c) ∈ T4set) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem T4_sub : ∀ a b c : Fin 22, (a, b, c) ∈ T4set →
    a < b ∧ b < c ∧ a.val ∉ ({2, 3, 6, 7, 11} : Finset ℕ) ∧ b.val ∉ ({2, 3, 6, 7, 11} : Finset ℕ) ∧
      c.val ∉ ({2, 3, 6, 7, 11} : Finset ℕ) := by
  decide +kernel

theorem part5 : ImplementsUpToClifford 8
    (fun z => tExponent (fun _ => 1) mat41
      (fun a => if a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ) then 0 else z a))
    (fun z =>
      let tof : (Fin 5 → Fin 22) → ZMod 8 := fun e =>
        liftBit 8 (z (e 0) * z (e 1) * z (e 2) + z (e 2) * z (e 3) * z (e 4))
      4 * tof ![9, 14, 0, 10, 13] + 4 * tof ![1, 8, 12, 4, 5]) := by
  refine ⟨0, fun _ => 0, fun _ _ => 0, fun z => ?_⟩
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
  rw [texp_eq]
  have hpt : ∀ a b c : Fin 22,
      (if a < b ∧ b < c ∧ cond41 a b c then
        liftBit 8 ((fun a : Fin 22 => if a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ) then 0 else z a) a *
          (fun a : Fin 22 => if a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ) then 0 else z a) b *
          (fun a : Fin 22 => if a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ) then 0 else z a) c) else 0) =
        if (a, b, c) ∈ T4set then liftBit 8 (z a * z b * z c) else 0 := by
    intro a b c
    by_cases hT : (a, b, c) ∈ T4set
    · obtain ⟨hab, hbc, ha, hb, hc⟩ := T4_sub a b c hT
      rw [if_pos hT, if_pos ⟨hab, hbc, (cond41_iff a b c).mpr ((T4_model a b c hab hbc ha hb hc).mpr hT)⟩]
      simp only [if_neg ha, if_neg hb, if_neg hc]
    · rw [if_neg hT]
      by_cases hZa : a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ)
      · split_ifs <;> simp [hZa, liftBit]
      · by_cases hZb : b.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ)
        · split_ifs <;> simp [hZb, liftBit]
        · by_cases hZc : c.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ)
          · split_ifs <;> simp [hZc, liftBit]
          · rw [if_neg]
            rintro ⟨hab, hbc, hcd⟩
            exact hT ((T4_model a b c hab hbc hZa hZb hZc).mp ((cond41_iff a b c).mp hcd))
  simp only [hpt]
  have hsum : ∀ f : Fin 22 × Fin 22 × Fin 22 → ZMod 8,
      ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22, (if (a, b, c) ∈ T4set then f (a, b, c) else 0) =
        ∑ t ∈ T4set, f t := by
    intro f
    have : ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22, (if (a, b, c) ∈ T4set then f (a, b, c) else 0) =
        ∑ t : Fin 22 × Fin 22 × Fin 22, (if t ∈ T4set then f t else 0) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    rw [this, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum (fun t => liftBit 8 (z t.1 * z t.2.1 * z t.2.2))]
  have h8 : (8 : ZMod 8) = 0 := by decide
  simp only [T4set]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, lift_add]
  have e1 : z 9 * z 14 * z 0 = z 0 * z 9 * z 14 := by ring
  have e2 : z 12 * z 4 * z 5 = z 4 * z 5 * z 12 := by ring
  rw [e1, e2]
  linear_combination (liftBit 8 (z 0 * z 9 * z 14) * liftBit 8 (z 0 * z 10 * z 13) +
    liftBit 8 (z 1 * z 8 * z 12) * liftBit 8 (z 4 * z 5 * z 12)) * h8

end A19C41

open A19C41 in
theorem solution :
    IsXGenerator mat41 15 ∧ zDistance mat41 15 = 4 ∧ xDistance mat41 15 = 16 ∧
      ImplementsUpToClifford 8 (tExponent (fun _ => 1) mat41)
        (fun z => 4 * ∑ a : Fin 22, ∑ b : Fin 22, ∑ c : Fin 22,
          if a < b ∧ b < c ∧ c.val < 15 ∧ ∀ x, mat41 a x * mat41 b x * mat41 c x = ∏ i, x i
          then liftBit 8 (z a * z b * z c) else 0) ∧
      ImplementsUpToClifford 8
        (fun z => tExponent (fun _ => 1) mat41
          (fun a => if a.val ∈ ({2, 3, 6, 7, 11} : Finset ℕ) then 0 else z a))
        (fun z =>
          let tof : (Fin 5 → Fin 22) → ZMod 8 := fun e =>
            liftBit 8 (z (e 0) * z (e 1) * z (e 2) + z (e 2) * z (e 3) * z (e 4))
          4 * tof ![9, 14, 0, 10, 13] + 4 * tof ![1, 8, 12, 4, 5]) :=
  ⟨xgen, zdist, xdist, part4, part5⟩
