-- Prove2me | solution 1 for CityDMO.main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T12:17:02.547827+00:00
-- url     : https://prove2.me/submissions/47addbb1-06b5-4bbb-8cda-19027d9bdf00

import Definitions.hex_7c.hex_d6.Def_CityDMO

-- ===== Prob =====

namespace CityDMO

lemma prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun x => E (e x)) = prob E := by
  classical
  unfold prob
  have h1 : (Finset.univ.filter fun x => E (e x)).card = (Finset.univ.filter E).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rw [Fintype.card_congr e]
  congr 2

lemma prob_fst {Ω A : Type*} [Fintype Ω] [Fintype A] [Nonempty A] (E : Ω → Prop) :
    prob (fun x : Ω × A => E x.1) = prob E := by
  classical
  unfold prob
  have : (Finset.univ.filter fun x : Ω × A => E x.1) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext; simp
  rw [this, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right]
  exact_mod_cast Fintype.card_ne_zero

lemma prob_empty {Ω : Type*} [Fintype Ω] [IsEmpty Ω] (E : Ω → Prop) : prob E = 0 := by
  unfold prob; simp

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

lemma prob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_univ _

lemma prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ x, E x ↔ F x) :
    prob E = prob F := by
  have : E = F := funext fun x => propext (h x)
  rw [this]

end CityDMO

-- ===== Correct =====

namespace CityDMO

theorem correct' {n ℓ k : ℕ} (P : PIR n ℓ) (hP : P.Correct) (σ b₀ b₁ : Bool)
    (w : Fin k → RCoin P) (v : Fin k → SCoin P) :
    output P σ b₀ b₁ w v = if σ then b₁ else b₀ := by
  have hd : (fun t => P.decode (w t).1.1.1 (w t).2 (ans P (w t) (v t))) =
      fun t => (v t).1 (w t).1.1.1 := funext fun t => hP _ _ _ _
  cases σ <;> simp only [output, masks, order, hd] <;> simp

end CityDMO

-- ===== Receiver =====

namespace CityDMO

variable {n ℓ k : ℕ} (P : PIR n ℓ)

/-- swap a pair -/
def pswap (p : Pair n) : Pair n := ⟨(p.1.2, p.1.1), fun h => p.2 h.symm⟩

def pswapEquiv : Pair n ≃ Pair n where
  toFun := pswap
  invFun := pswap
  left_inv p := by rfl
  right_inv p := by rfl

/-- resampling coordinate `t` -/
def updEquiv {C A : Type*} (t : Fin k) (σ : A ≃ A) :
    (C × (Fin k → A)) × A ≃ (C × (Fin k → A)) × A where
  toFun x := ((x.1.1, Function.update x.1.2 t (σ x.2)), x.1.2 t)
  invFun y := ((y.1.1, Function.update y.1.2 t y.2), σ.symm (y.1.2 t))
  left_inv x := by
    rcases x with ⟨⟨c, ws⟩, z⟩
    simp
  right_inv y := by
    rcases y with ⟨⟨c, ws⟩, z⟩
    simp

lemma prob_upd {C A : Type*} [Fintype C] [Fintype A] (t : Fin k) (σ : A ≃ A)
    (E : C × (Fin k → A) → Prop) :
    prob (fun x : (C × (Fin k → A)) × A => E (x.1.1, Function.update x.1.2 t (σ x.2))) =
      prob E := by
  by_cases hA : Nonempty A
  · have := prob_equiv (updEquiv (C := C) t σ) (fun y => E y.1)
    simp only [updEquiv, Equiv.coe_fn_mk] at this
    rw [this, prob_fst]
  · have : IsEmpty A := not_nonempty_iff.mp hA
    have : IsEmpty (Fin k → A) := by
      refine ⟨fun f => IsEmpty.false (f t)⟩
    rw [prob_empty, prob_empty]

/-- hybrid probabilities -/
noncomputable def hp (D : Dist (Fin k → P.Q × (Fin n × Fin n))) (t : ℕ) : ℝ :=
  prob (fun u : D.C × (Fin k → RCoin P) => D.run u.1 (hyb P t u.2) = true)

lemma hyb_upd0 (t : Fin k) (ws : Fin k → RCoin P) (p : Pair n) (r : P.R) :
    Function.update (hyb P t.val ws) t (P.query p.1.1 r, p.1) =
      hyb P t.val (Function.update ws t (p, r)) := by
  funext u
  by_cases h : u = t
  · subst h; simp [hyb, rmsg, order]
  · simp [hyb, Function.update_of_ne h]

lemma hyb_upd1 (t : Fin k) (ws : Fin k → RCoin P) (p : Pair n) (r : P.R) :
    Function.update (hyb P t.val ws) t (P.query p.1.2 r, p.1) =
      hyb P (t.val + 1) (Function.update ws t (pswap p, r)) := by
  funext u
  by_cases h : u = t
  · subst h; simp [hyb, rmsg, order, pswap]
  · have hv : u.val ≠ t.val := fun e => h (Fin.ext e)
    have : decide (u < t) = decide (u ≤ t) := by
      apply decide_eq_decide.mpr; rw [Fin.lt_def, Fin.le_def]; omega
    simp [hyb, Function.update_of_ne h, this]

lemma advPIR_red (D : Dist (Fin k → P.Q × (Fin n × Fin n))) (t : Fin k) :
    advPIR P (red P D t) = |hp P D t.val - hp P D (t.val + 1)| := by
  unfold advPIR
  congr 1
  congr 1
  · have := prob_upd (C := D.C) t (Equiv.refl (RCoin P))
      (fun u => D.run u.1 (hyb P t.val u.2) = true)
    rw [hp, ← this]
    apply prob_congr
    rintro ⟨⟨c, ws⟩, p, r⟩
    simp only [red, Equiv.refl_apply]
    rw [hyb_upd0]
  · have := prob_upd (C := D.C) t (Equiv.prodCongr pswapEquiv (Equiv.refl P.R))
      (fun u => D.run u.1 (hyb P (t.val + 1) u.2) = true)
    rw [hp, ← this]
    apply prob_congr
    rintro ⟨⟨c, ws⟩, p, r⟩
    simp only [red, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
    rw [hyb_upd1]
    rfl

theorem receiver_private' (D : Dist (Fin k → P.Q × (Fin n × Fin n))) :
    advR P D ≤ ∑ t : Fin k, advPIR P (red P D t) := by
  have h0 : advR P D = |hp P D 0 - hp P D k| := by
    unfold advR hp
    congr 3
    · funext u; congr 2; funext t; simp [hyb]
  rw [h0]
  simp_rw [advPIR_red]
  rw [Fin.sum_univ_eq_sum_range (fun i => |hp P D i - hp P D (i + 1)|)]
  have := Finset.sum_range_sub (fun i => hp P D i) k
  rw [abs_sub_comm, ← this]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro i _
  rw [abs_sub_comm]

end CityDMO

-- ===== Guess =====

namespace CityDMO

open Finset

variable {n ℓ : ℕ} (P : PIR n ℓ)

lemma key_count (hP : P.Correct) (i : Fin n) (r : P.R) (s : P.S)
    (gj : {j : Fin n // j ≠ i} → Bits ℓ → Bool) :
    2 ^ n ≤ 2 ^ ℓ + ∑ j : {j : Fin n // j ≠ i},
      (univ.filter fun x : DB n => gj j (P.answer x (P.query i r) s) ≠ x j.1).card := by
  classical
  set a : DB n → Bits ℓ := fun x => P.answer x (P.query i r) s with ha
  let good := univ.filter fun x : DB n => ∀ j : {j : Fin n // j ≠ i}, gj j (a x) = x j.1
  let bad := univ.filter fun x : DB n => ∃ j : {j : Fin n // j ≠ i}, gj j (a x) ≠ x j.1
  have hgood : good.card ≤ 2 ^ ℓ := by
    have : good.card ≤ (univ : Finset (Bits ℓ)).card := by
      apply Finset.card_le_card_of_injOn a
      · intro x _; simp
      · intro x hx y hy hxy
        simp only [good, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx hy
        funext m
        by_cases hm : m = i
        · subst hm
          have h1 := hP x m r s
          have h2 := hP y m r s
          simp only [a] at hxy
          rw [← h1, ← h2, hxy]
        · have := hx ⟨m, hm⟩
          have h' := hy ⟨m, hm⟩
          simp only at this h'
          rw [← this, ← h', hxy]
    simpa using this
  have hbad : bad.card ≤ ∑ j : {j : Fin n // j ≠ i},
      (univ.filter fun x : DB n => gj j (a x) ≠ x j.1).card := by
    have : bad ⊆ univ.biUnion fun j : {j : Fin n // j ≠ i} =>
        univ.filter fun x : DB n => gj j (a x) ≠ x j.1 := by
      intro x hx
      simp only [bad, mem_filter, mem_univ, true_and] at hx
      obtain ⟨j, hj⟩ := hx
      simp only [mem_biUnion, mem_univ, mem_filter, true_and]
      exact ⟨j, hj⟩
    exact (card_le_card this).trans card_biUnion_le
  have hsum : good.card + bad.card = 2 ^ n := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (DB n))) (fun x : DB n => ∀ j : {j : Fin n // j ≠ i}, gj j (a x) = x j.1)
    simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, not_forall] at this
    convert this using 2
  change good.card ≤ 2 ^ ℓ at hgood
  change bad.card ≤ ∑ j : {j : Fin n // j ≠ i},
      (univ.filter fun x : DB n => gj j (P.answer x (P.query i r) s) ≠ x j.1).card at hbad
  omega

/-- Pairs as a sigma type. -/
def pairEquiv : Pair n ≃ Σ i : Fin n, {j : Fin n // j ≠ i} where
  toFun p := ⟨p.1.1, ⟨p.1.2, fun h => p.2 h.symm⟩⟩
  invFun q := ⟨(q.1, q.2.1), fun h => q.2.2 h.symm⟩
  left_inv p := rfl
  right_inv q := rfl

lemma card_ne (i : Fin n) : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

lemma sum_pair {M : Type*} [AddCommMonoid M] (f : Pair n → M) :
    ∑ p : Pair n, f p = ∑ i : Fin n, ∑ j : {j : Fin n // j ≠ i}, f ((pairEquiv).symm ⟨i, j⟩) := by
  rw [← (Equiv.sum_comp (pairEquiv (n := n)).symm f), Fintype.sum_sigma]

lemma card_pair : Fintype.card (Pair n) = n * (n - 1) := by
  rw [Fintype.card_congr pairEquiv, Fintype.card_sigma]
  simp [card_ne]

lemma ind_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    ((univ.filter E).card : ℝ) = ∑ ω, if E ω then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]

lemma prob_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = (∑ ω, if E ω then (1 : ℝ) else 0) / Fintype.card Ω := by
  unfold prob
  rw [← ind_sum]
  congr 3
  ext x; simp

lemma prob_not {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) :
    prob (fun ω => ¬ E ω) = 1 - prob E := by
  classical
  rw [prob_eq_sum, prob_eq_sum]
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  have : ∀ ω, ((if ¬ E ω then (1 : ℝ) else 0) + if E ω then 1 else 0) = 1 := by
    intro ω; by_cases h : E ω <;> simp [h]
  rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun ω _ => this ω)]
  simp

theorem guess_bound' (hP : P.Correct) (g : Pair n → P.R → Bits ℓ → Bool) :
    prob (fun u : RCoin P × SCoin P => g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2) ≤
      1 - δ n ℓ := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : δ n ℓ = 0 := by
      unfold δ; have : n - 1 = 0 := by omega
      simp [this]
    rw [this, sub_zero]; exact prob_le_one _
  have hne : Nonempty (Pair n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  -- probability of a wrong guess
  set W : RCoin P × SCoin P → Prop :=
    fun u => ¬ g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2 with hW
  have hneg := prob_not (Ω := RCoin P × SCoin P)
    (fun u => g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2)
  suffices h : δ n ℓ ≤ prob W by
    rw [hW] at h; linarith
  rw [prob_eq_sum]
  have hcard : (Fintype.card (RCoin P × SCoin P) : ℝ) =
      (n * (n - 1 : ℕ) : ℝ) * Fintype.card P.R * (2 ^ n * Fintype.card P.S) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_pair]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  have hR : (0 : ℝ) < Fintype.card P.R := by exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < Fintype.card P.S := by exact_mod_cast Fintype.card_pos
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- lower bound on the sum
  have hsum : (n : ℝ) * Fintype.card P.R * Fintype.card P.S * ((2 : ℝ) ^ n - 2 ^ ℓ) ≤
      ∑ ω : RCoin P × SCoin P, if W ω then (1 : ℝ) else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_pair]
    have : ∀ i : Fin n, (Fintype.card P.R : ℝ) * Fintype.card P.S * ((2 : ℝ) ^ n - 2 ^ ℓ) ≤
        ∑ j : {j : Fin n // j ≠ i}, ∑ r : P.R, ∑ y : DB n × P.S,
          (if W (((pairEquiv).symm ⟨i, j⟩, r), y) then (1 : ℝ) else 0) := by
      intro i
      have e1 : ∀ j : {j : Fin n // j ≠ i}, ∑ r : P.R, ∑ y : DB n × P.S,
          (if W (((pairEquiv).symm ⟨i, j⟩, r), y) then (1 : ℝ) else 0) =
          ∑ r : P.R, ∑ s : P.S, ((univ.filter fun x : DB n =>
            g ((pairEquiv).symm ⟨i, j⟩) r (P.answer x (P.query i r) s) ≠ x j.1).card : ℝ) := by
        intro j
        apply Finset.sum_congr rfl; intro r _
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        rw [ind_sum]
        rfl
      simp_rw [e1]
      rw [Finset.sum_comm]
      have : (Fintype.card P.R : ℝ) * Fintype.card P.S * ((2 : ℝ) ^ n - 2 ^ ℓ) =
          ∑ r : P.R, ∑ s : P.S, ((2 : ℝ) ^ n - 2 ^ ℓ) := by
        simp [Finset.sum_const, Finset.card_univ]; ring
      rw [this]
      apply Finset.sum_le_sum; intro r _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro s _
      have := key_count P hP i r s (fun j => g ((pairEquiv).symm ⟨i, j⟩) r)
      have h' : ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ ℓ + ∑ j : {j : Fin n // j ≠ i},
          (univ.filter fun x : DB n =>
            g ((pairEquiv).symm ⟨i, j⟩) r (P.answer x (P.query i r) s) ≠ x j.1).card : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'
      linarith
    calc (n : ℝ) * Fintype.card P.R * Fintype.card P.S * ((2 : ℝ) ^ n - 2 ^ ℓ)
        = ∑ i : Fin n, (Fintype.card P.R : ℝ) * Fintype.card P.S * ((2 : ℝ) ^ n - 2 ^ ℓ) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  rw [hcard, le_div_iff₀ (by positivity)]
  unfold δ
  rw [div_mul_eq_mul_div, div_le_iff₀ hn1]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have : (1 - (2 : ℝ) ^ ℓ / 2 ^ n) * (↑n * ↑(n - 1) * ↑(Fintype.card P.R) * (2 ^ n * ↑(Fintype.card P.S))) =
      ((n : ℝ) * Fintype.card P.R * Fintype.card P.S * ((2 : ℝ) ^ n - 2 ^ ℓ)) * ((n - 1 : ℕ) : ℝ) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hsum hn1.le

end CityDMO

-- ===== XorAmp =====

namespace CityDMO

open Finset

/-- `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

lemma xorAll_succ {k : ℕ} (f : Fin (k + 1) → Bool) :
    xorAll f = xor (f 0) (xorAll fun t => f t.succ) := by
  simp [xorAll, List.ofFn_succ]

lemma sgn_xorAll : ∀ {k : ℕ} (f : Fin k → Bool), sgn (xorAll f) = ∏ t, sgn (f t)
  | 0, f => by simp [xorAll, sgn]
  | k + 1, f => by
    rw [xorAll_succ, sgn_xor, sgn_xorAll, Fin.prod_univ_succ]

/-- The abstract XOR-amplification bound. -/
lemma amp {k : ℕ} {W V A : Type*} [Fintype W] [Fintype V] [Fintype A] [DecidableEq A]
    (ans : W → V → A) (y : W → V → Bool) (d : (Fin k → W) → (Fin k → A) → ℝ)
    (hd : ∀ w α, |d w α| ≤ 1) :
    |∑ w : Fin k → W, ∑ v : Fin k → V,
        d w (fun t => ans (w t) (v t)) * ∏ t, sgn (y (w t) (v t))| ≤
      (∑ w₁ : W, ∑ a : A, |∑ v₁ : V, if ans w₁ v₁ = a then sgn (y w₁ v₁) else 0|) ^ k := by
  classical
  set B : W → A → ℝ := fun w₁ a => ∑ v₁ : V, if ans w₁ v₁ = a then sgn (y w₁ v₁) else 0 with hB
  have inner : ∀ w : Fin k → W, ∑ v : Fin k → V,
      d w (fun t => ans (w t) (v t)) * ∏ t, sgn (y (w t) (v t)) =
      ∑ α : Fin k → A, d w α * ∏ t, B (w t) (α t) := by
    intro w
    have h1 : ∀ v : Fin k → V, d w (fun t => ans (w t) (v t)) * ∏ t, sgn (y (w t) (v t)) =
        ∑ α : Fin k → A, d w α * ∏ t, (if ans (w t) (v t) = α t then sgn (y (w t) (v t)) else 0) := by
      intro v
      rw [Finset.sum_eq_single (fun t => ans (w t) (v t))]
      · simp
      · intro α _ hα
        have : ∃ t, ans (w t) (v t) ≠ α t := by
          by_contra h; push_neg at h; exact hα (funext fun t => (h t).symm)
        obtain ⟨t, ht⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), mul_zero]
      · simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    rw [← Finset.mul_sum]
    congr 1
    simp only [hB]
    rw [Fintype.prod_sum (fun t (v₁ : V) => if ans (w t) v₁ = α t then sgn (y (w t) v₁) else 0)]
  simp_rw [inner]
  calc |∑ w : Fin k → W, ∑ α : Fin k → A, d w α * ∏ t, B (w t) (α t)|
      ≤ ∑ w : Fin k → W, ∑ α : Fin k → A, |d w α * ∏ t, B (w t) (α t)| := by
        refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin k → W, ∑ α : Fin k → A, ∏ t, |B (w t) (α t)| := by
        apply Finset.sum_le_sum; intro w _; apply Finset.sum_le_sum; intro α _
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hd w α)
    _ = ∑ w : Fin k → W, ∏ t, ∑ a : A, |B (w t) a| := by
        apply Finset.sum_congr rfl; intro w _
        rw [Fintype.prod_sum (fun t (a : A) => |B (w t) a|)]
    _ = (∑ w₁ : W, ∑ a : A, |B w₁ a|) ^ k := by
        rw [Fintype.sum_pow]

end CityDMO

-- ===== Sender =====

namespace CityDMO

open Finset

variable {n ℓ : ℕ} (P : PIR n ℓ)

/-- per-run signed count `B` -/
noncomputable def Bc (w₁ : RCoin P) (a : Bits ℓ) : ℝ :=
  ∑ v₁ : SCoin P, if ans P w₁ v₁ = a then sgn (v₁.1 w₁.1.1.2) else 0

lemma M_bound (hP : P.Correct) :
    ∑ w₁ : RCoin P, ∑ a : Bits ℓ, |Bc P w₁ a| ≤
      (1 - 2 * δ n ℓ) * (Fintype.card (RCoin P) * Fintype.card (SCoin P)) := by
  classical
  let g : Pair n → P.R → Bits ℓ → Bool := fun p r a => decide (Bc P (p, r) a < 0)
  have habs : ∀ w₁ a, |Bc P w₁ a| = ∑ v₁ : SCoin P, if ans P w₁ v₁ = a then
      (if g w₁.1 w₁.2 a = v₁.1 w₁.1.1.2 then (1 : ℝ) else -1) else 0 := by
    intro w₁ a
    by_cases h : Bc P w₁ a < 0
    · rw [abs_of_neg h]
      have hg : g w₁.1 w₁.2 a = true := by simp [g, h]
      rw [hg]; unfold Bc; rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro v₁ _
      by_cases h1 : ans P w₁ v₁ = a <;> cases v₁.1 w₁.1.1.2 <;> simp [h1, sgn]
    · rw [abs_of_nonneg (not_lt.mp h)]
      have hg : g w₁.1 w₁.2 a = false := by simp [g, h]
      rw [hg]; unfold Bc
      apply Finset.sum_congr rfl; intro v₁ _
      by_cases h1 : ans P w₁ v₁ = a <;> cases v₁.1 w₁.1.1.2 <;> simp [h1, sgn]
  simp_rw [habs]
  have hcol : ∀ w₁ : RCoin P, ∑ a : Bits ℓ, ∑ v₁ : SCoin P, (if ans P w₁ v₁ = a then
      (if g w₁.1 w₁.2 a = v₁.1 w₁.1.1.2 then (1 : ℝ) else -1) else 0) =
      ∑ v₁ : SCoin P, (if g w₁.1 w₁.2 (ans P w₁ v₁) = v₁.1 w₁.1.1.2 then (1 : ℝ) else -1) := by
    intro w₁
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v₁ _
    rw [Finset.sum_ite_eq]; simp
  simp_rw [hcol]
  rw [← Fintype.sum_prod_type' (f := fun w₁ v₁ =>
    if g w₁.1 w₁.2 (ans P w₁ v₁) = v₁.1 w₁.1.1.2 then (1 : ℝ) else -1)]
  have hgb := guess_bound' P hP g
  rw [prob_eq_sum] at hgb
  set N : ℝ := (Fintype.card (RCoin P × SCoin P) : ℝ)
  have hN : (Fintype.card (RCoin P) : ℝ) * Fintype.card (SCoin P) = N := by
    simp [N, Fintype.card_prod]
  rw [hN]
  have hsplit : (∑ u : RCoin P × SCoin P,
      if g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2 then (1 : ℝ) else -1) =
      2 * (∑ u : RCoin P × SCoin P,
        if g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2 then (1 : ℝ) else 0) - N := by
    have : N = ∑ _u : RCoin P × SCoin P, (1 : ℝ) := by simp [N]
    rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    split_ifs <;> ring
  rw [hsplit]
  rcases (Nat.eq_zero_or_pos (Fintype.card (RCoin P × SCoin P))) with h0 | hpos
  · have : N = 0 := by simp [N, h0]
    have hS : (∑ u : RCoin P × SCoin P,
        if g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2 then (1 : ℝ) else 0) = 0 := by
      rw [Fintype.card_eq_zero_iff] at h0
      simp
    rw [this, hS]; simp
  · have hNp : (0 : ℝ) < N := by simp only [N]; exact_mod_cast hpos
    rw [div_le_iff₀ hNp] at hgb
    nlinarith

/-- the view as a function of coins, answers and the masked other bit -/
def Ψ (σ b : Bool) {k : ℕ} (w : Fin k → RCoin P) (α : Fin k → Bits ℓ) (β : Bool) : RView P k :=
  (w, α, if σ then (β, xor b (xorAll fun t => P.decode (w t).1.1.1 (w t).2 (α t)))
    else (xor b (xorAll fun t => P.decode (w t).1.1.1 (w t).2 (α t)), β))

lemma rview_eq (hP : P.Correct) (σ b b' : Bool) {k : ℕ} (w : Fin k → RCoin P)
    (v : Fin k → SCoin P) :
    rview P σ b b' w v = Ψ P σ b w (fun t => ans P (w t) (v t))
      (xor b' (xorAll fun t => (v t).1 (w t).1.1.2)) := by
  have hd : (fun t => P.decode (w t).1.1.1 (w t).2 (ans P (w t) (v t))) =
      fun t => (v t).1 (w t).1.1.1 := funext fun t => hP _ _ _ _
  cases σ <;> simp [rview, Ψ, masks, order, hd]

theorem sender_private' {k : ℕ} (hP : P.Correct) (σ b : Bool) (A : RView P k → Bool) :
    advS P σ b A ≤ (1 - 2 * δ n ℓ) ^ k := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : δ n ℓ = 0 := by
      unfold δ; have : n - 1 = 0 := by omega
      simp [this]
    rw [this]; simp only [mul_zero, sub_zero, one_pow]
    unfold advS
    rw [abs_sub_le_iff]
    constructor <;> linarith [prob_le_one (fun u : (Fin k → RCoin P) × (Fin k → SCoin P) =>
      A (rview P σ b false u.1 u.2) = true), prob_le_one (fun u : (Fin k → RCoin P) × (Fin k → SCoin P) =>
      A (rview P σ b true u.1 u.2) = true), prob_nonneg (fun u : (Fin k → RCoin P) × (Fin k → SCoin P) =>
      A (rview P σ b false u.1 u.2) = true), prob_nonneg (fun u : (Fin k → RCoin P) × (Fin k → SCoin P) =>
      A (rview P σ b true u.1 u.2) = true)]
  have hne : Nonempty (Pair n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  let f : (Fin k → RCoin P) → (Fin k → Bits ℓ) → Bool → ℝ :=
    fun w α β => if A (Ψ P σ b w α β) = true then 1 else 0
  let d : (Fin k → RCoin P) → (Fin k → Bits ℓ) → ℝ := fun w α => f w α false - f w α true
  have hd : ∀ w α, |d w α| ≤ 1 := by
    intro w α; simp only [d, f]; split_ifs <;> norm_num
  let X : (Fin k → RCoin P) → (Fin k → SCoin P) → Bool :=
    fun w v => xorAll fun t => (v t).1 (w t).1.1.2
  have hdiff : ∀ w v, f w (fun t => ans P (w t) (v t)) (xor false (X w v)) -
      f w (fun t => ans P (w t) (v t)) (xor true (X w v)) =
      d w (fun t => ans P (w t) (v t)) * ∏ t, sgn ((v t).1 (w t).1.1.2) := by
    intro w v
    rw [← sgn_xorAll]
    change _ = _ * sgn (X w v)
    cases X w v <;> simp [d, sgn]
  have hamp := amp (k := k) (ans P) (fun w₁ v₁ => v₁.1 w₁.1.1.2) d hd
  have hM := M_bound P hP
  set M := ∑ w₁ : RCoin P, ∑ a : Bits ℓ, |Bc P w₁ a| with hMdef
  have hM' : (∑ w₁ : RCoin P, ∑ a : Bits ℓ,
      |∑ v₁ : SCoin P, if ans P w₁ v₁ = a then sgn (v₁.1 w₁.1.1.2) else 0|) = M := rfl
  rw [hM'] at hamp
  set N₁ : ℝ := Fintype.card (RCoin P) * Fintype.card (SCoin P) with hN₁
  have hN₁p : 0 < N₁ := by
    have : 0 < Fintype.card (RCoin P) := Fintype.card_pos
    have : 0 < Fintype.card (SCoin P) := Fintype.card_pos
    positivity
  have hcard : (Fintype.card ((Fin k → RCoin P) × (Fin k → SCoin P)) : ℝ) = N₁ ^ k := by
    simp [Fintype.card_prod, Fintype.card_fun, N₁, mul_pow]
  unfold advS
  rw [prob_eq_sum, prob_eq_sum, hcard, ← sub_div, abs_div, abs_of_pos (pow_pos hN₁p k)]
  have hsum : (∑ u : (Fin k → RCoin P) × (Fin k → SCoin P),
        if A (rview P σ b false u.1 u.2) = true then (1 : ℝ) else 0) -
      (∑ u : (Fin k → RCoin P) × (Fin k → SCoin P),
        if A (rview P σ b true u.1 u.2) = true then (1 : ℝ) else 0) =
      ∑ w : Fin k → RCoin P, ∑ v : Fin k → SCoin P,
        d w (fun t => ans P (w t) (v t)) * ∏ t, sgn ((v t).1 (w t).1.1.2) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro v _
    rw [← hdiff, rview_eq P hP, rview_eq P hP]
  rw [hsum, div_le_iff₀ (pow_pos hN₁p k)]
  refine hamp.trans ?_
  rw [← mul_pow]
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact pow_le_pow_left₀ hM0 hM k

end CityDMO

-- ===== NoStat =====

namespace CityDMO

open Finset

variable {n ℓ : ℕ} (P : PIR n ℓ)

open Classical in
/-- number of coins giving query `q` for index `i` -/
noncomputable def cnt (i : Fin n) (q : P.Q) : ℕ := (univ.filter fun r : P.R => P.query i r = q).card

open Classical in
/-- the optimal deterministic distinguisher -/
noncomputable def Dopt : Dist (Pair n × P.Q) where
  C := Unit
  run _ z := decide (cnt P z.1.1.2 z.2 < cnt P z.1.1.1 z.2)

open Classical in
lemma sum_fiber (i : Fin n) (S : Finset P.Q) (hS : ∀ r, P.query i r ∈ S) (h : P.Q → ℝ) :
    ∑ r : P.R, h (P.query i r) = ∑ q ∈ S, (cnt P i q : ℝ) * h q := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := S) (g := P.query i)
    (fun r _ => hS r)]
  apply Finset.sum_congr rfl; intro q _
  rw [Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2])]
  rw [Finset.sum_const, nsmul_eq_mul]
  rfl

lemma term_le (a b : ℕ) (m : Prop) [Decidable m] (hm : m ↔ b = 0) :
    (a : ℝ) * (if m then 1 else 0) ≤
      (a : ℝ) * (if b < a then 1 else 0) - (b : ℝ) * (if b < a then 1 else 0) := by
  by_cases h0 : b = 0
  · subst h0
    rw [if_pos (hm.mpr rfl)]
    by_cases hc : 0 < a
    · simp [hc]
    · have : a = 0 := by omega
      simp [this]
  · rw [if_neg (fun h => h0 (hm.mp h))]
    by_cases hc : b < a
    · rw [if_pos hc]
      have : (b : ℝ) ≤ a := by exact_mod_cast hc.le
      nlinarith
    · rw [if_neg hc]; simp

open Classical in
lemma per_pair (p : Pair n) :
    ∑ r : P.R, (if ¬ ∃ r', P.query p.1.2 r' = P.query p.1.1 r then (1 : ℝ) else 0) ≤
      ∑ r : P.R, ((if (Dopt P).run () (p, P.query p.1.1 r) = true then (1 : ℝ) else 0) -
        (if (Dopt P).run () (p, P.query p.1.2 r) = true then (1 : ℝ) else 0)) := by
  let S : Finset P.Q := univ.image (P.query p.1.1) ∪ univ.image (P.query p.1.2)
  have hi : ∀ r, P.query p.1.1 r ∈ S := fun r => by simp [S]
  have hj : ∀ r, P.query p.1.2 r ∈ S := fun r => by simp [S]
  rw [Finset.sum_sub_distrib]
  rw [sum_fiber P p.1.1 S hi (fun q => if ¬ ∃ r', P.query p.1.2 r' = q then (1 : ℝ) else 0)]
  rw [sum_fiber P p.1.1 S hi (fun q => if (Dopt P).run () (p, q) = true then (1 : ℝ) else 0)]
  rw [sum_fiber P p.1.2 S hj (fun q => if (Dopt P).run () (p, q) = true then (1 : ℝ) else 0)]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum; intro q _
  simp only [Dopt, decide_eq_true_eq]
  apply term_le
  simp [cnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem no_statistical' (hP : P.Correct) : ∃ D : Dist (Pair n × P.Q), δ n ℓ ≤ advPIR P D := by
  classical
  refine ⟨Dopt P, ?_⟩
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : δ n ℓ = 0 := by
      unfold δ; have : n - 1 = 0 := by omega
      simp [this]
    rw [this]; exact abs_nonneg _
  have hne : Nonempty (Pair n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  -- the guesser
  let pre : Pair n → P.Q → P.R := fun p q =>
    if h : ∃ r', P.query p.1.2 r' = q then h.choose else Classical.arbitrary _
  let g : Pair n → P.R → Bits ℓ → Bool := fun p r a => P.decode p.1.2 (pre p (P.query p.1.1 r)) a
  have hgood : ∀ (u : RCoin P × SCoin P), (∃ r', P.query u.1.1.1.2 r' = P.query u.1.1.1.1 u.1.2) →
      g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2 := by
    intro u h
    have key : ∀ r', P.query u.1.1.1.2 r' = P.query u.1.1.1.1 u.1.2 →
        P.decode u.1.1.1.2 r' (P.answer u.2.1 (P.query u.1.1.1.1 u.1.2) u.2.2) = u.2.1 u.1.1.1.2 := by
      intro r' hr; rw [← hr]; exact hP _ _ _ _
    simp only [g, pre, dif_pos h, ans]
    exact key _ h.choose_spec
  have hgb := guess_bound' P hP g
  have hnot := prob_not (Ω := RCoin P × SCoin P)
    (fun u => g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2)
  -- wrong probability at least δ
  have hW : δ n ℓ ≤ prob (fun u : RCoin P × SCoin P => ¬ g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2) := by
    rw [hnot]; linarith
  rw [prob_eq_sum] at hW
  -- bound wrong by miss
  have hRC : (0 : ℝ) < Fintype.card (RCoin P) := by exact_mod_cast Fintype.card_pos
  have hSC : (0 : ℝ) < Fintype.card (SCoin P) := by exact_mod_cast Fintype.card_pos
  have hle : (∑ u : RCoin P × SCoin P,
      if ¬ g u.1.1 u.1.2 (ans P u.1 u.2) = u.2.1 u.1.1.1.2 then (1 : ℝ) else 0) ≤
      (∑ w₁ : RCoin P, if ¬ ∃ r', P.query w₁.1.1.2 r' = P.query w₁.1.1.1 w₁.2 then (1 : ℝ) else 0) *
        Fintype.card (SCoin P) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_le_sum; intro w₁ _
    by_cases hm : ∃ r', P.query w₁.1.1.2 r' = P.query w₁.1.1.1 w₁.2
    · rw [if_neg (not_not.mpr hm), zero_mul]
      apply le_of_eq
      apply Finset.sum_eq_zero; intro v₁ _
      rw [if_neg (not_not.mpr (hgood (w₁, v₁) hm))]
    · rw [if_pos hm, one_mul]
      calc _ ≤ ∑ _v₁ : SCoin P, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = _ := by simp
  have hcard : (Fintype.card (RCoin P × SCoin P) : ℝ) =
      Fintype.card (RCoin P) * Fintype.card (SCoin P) := by simp [Fintype.card_prod]
  rw [hcard, le_div_iff₀ (by positivity)] at hW
  have hmiss : δ n ℓ * Fintype.card (RCoin P) ≤
      ∑ w₁ : RCoin P, if ¬ ∃ r', P.query w₁.1.1.2 r' = P.query w₁.1.1.1 w₁.2 then (1 : ℝ) else 0 := by
    have := hW.trans hle
    nlinarith
  -- relate to the advantage
  have hpairs := Finset.sum_le_sum (s := (univ : Finset (Pair n))) fun p _ => per_pair P p
  rw [← Fintype.sum_prod_type' (f := fun (p : Pair n) (r : P.R) =>
      if ¬ ∃ r', P.query p.1.2 r' = P.query p.1.1 r then (1 : ℝ) else 0)] at hpairs
  rw [← Fintype.sum_prod_type' (f := fun (p : Pair n) (r : P.R) =>
      ((if (Dopt P).run () (p, P.query p.1.1 r) = true then (1 : ℝ) else 0) -
        (if (Dopt P).run () (p, P.query p.1.2 r) = true then (1 : ℝ) else 0)))] at hpairs
  unfold advPIR
  rw [prob_eq_sum, prob_eq_sum, ← sub_div]
  have hU : ∀ F : (Dopt P).C × Pair n × P.R → ℝ, ∑ w, F w = ∑ w₁ : RCoin P, F ((), w₁) := by
    intro F
    exact Fintype.sum_equiv (Equiv.uniqueProd (RCoin P) Unit) _ _ (fun x => rfl)
  rw [hU, hU, ← Finset.sum_sub_distrib]
  have hc2 : (Fintype.card ((Dopt P).C × Pair n × P.R) : ℝ) = Fintype.card (RCoin P) := by
    have := Fintype.card_congr (α := (Dopt P).C × Pair n × P.R) (Equiv.uniqueProd (RCoin P) Unit)
    exact_mod_cast this
  rw [hc2]
  refine le_trans ?_ (le_abs_self _)
  rw [le_div_iff₀ hRC]
  exact hmiss.trans hpairs

end CityDMO

-- ===== Main =====

namespace CityDMO

variable {n ℓ : ℕ} (P : PIR n ℓ)

lemma one_sub_two_delta_nonneg (hP : P.Correct) (hn : 2 ≤ n) : 0 ≤ 1 - 2 * δ n ℓ := by
  have hne : Nonempty (Pair n) := ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩⟩
  have hM := M_bound P hP
  have hM0 : 0 ≤ ∑ w₁ : RCoin P, ∑ a : Bits ℓ, |Bc P w₁ a| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hN : (0 : ℝ) < Fintype.card (RCoin P) * Fintype.card (SCoin P) := by
    have : 0 < Fintype.card (RCoin P) := Fintype.card_pos
    have : 0 < Fintype.card (SCoin P) := Fintype.card_pos
    positivity
  by_contra h
  push_neg at h
  nlinarith

lemma pow_bound (hP : P.Correct) (hℓ : ℓ < n) (k : ℕ) :
    (1 - 2 * δ n ℓ) ^ k ≤ Real.exp (-((k : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have h0 : n - 1 = 0 := by omega
    have : δ n ℓ = 0 := by unfold δ; simp [h0]
    simp [this, h0]
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ ℓ / 2 ^ n ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (ℓ + 1) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at this; linarith
  have hδ : 1 / ((n - 1 : ℕ) : ℝ) ≤ 2 * δ n ℓ := by
    unfold δ
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hn1]
    linarith
  have hbase : 1 - 2 * δ n ℓ ≤ Real.exp (-(1 / ((n - 1 : ℕ) : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / ((n - 1 : ℕ) : ℝ)))
    linarith
  calc (1 - 2 * δ n ℓ) ^ k ≤ (Real.exp (-(1 / ((n - 1 : ℕ) : ℝ)))) ^ k :=
        pow_le_pow_left₀ (one_sub_two_delta_nonneg P hP hn) hbase k
    _ = Real.exp (-((k : ℝ) / ((n - 1 : ℕ) : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

theorem main' (hP : P.Correct) (hℓ : ℓ < n) (k : ℕ) :
    (∀ (σ b₀ b₁ : Bool) (w : Fin k → RCoin P) (v : Fin k → SCoin P),
        output P σ b₀ b₁ w v = if σ then b₁ else b₀) ∧
    (∀ (σ b : Bool) (A : RView P k → Bool),
        advS P σ b A ≤ Real.exp (-((k : ℝ) / ((n - 1 : ℕ) : ℝ)))) ∧
    (∀ D : CityDMO.Dist (Fin k → P.Q × (Fin n × Fin n)),
        advR P D ≤ ∑ t : Fin k, advPIR P (red P D t)) :=
  ⟨fun σ b₀ b₁ w v => correct' P hP σ b₀ b₁ w v,
   fun σ b A => (sender_private' P hP σ b A).trans (pow_bound P hP hℓ k),
   fun D => receiver_private' P D⟩

end CityDMO

open CityDMO in
theorem solution {n ℓ : ℕ} (P : PIR n ℓ) (hP : P.Correct) (hℓ : ℓ < n) (k : ℕ) :
    (∀ (σ b₀ b₁ : Bool) (w : Fin k → RCoin P) (v : Fin k → SCoin P),
        output P σ b₀ b₁ w v = if σ then b₁ else b₀) ∧
    (∀ (σ b : Bool) (A : RView P k → Bool),
        advS P σ b A ≤ Real.exp (-((k : ℝ) / ((n - 1 : ℕ) : ℝ)))) ∧
    (∀ D : CityDMO.Dist (Fin k → P.Q × (Fin n × Fin n)),
        advR P D ≤ ∑ t : Fin k, advPIR P (red P D t)) := by
  exact CityDMO.main' P hP hℓ k
