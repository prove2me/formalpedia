-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T17:44:23.664677+00:00
-- url     : https://prove2.me/submissions/544ed937-a0e7-4e4a-8f2c-f4ca95870e2f

import Mathlib
import Definitions.hex_d0.hex_b4.Def_ConstOverheadCompile_Main_Supplement_AppendixModels
import Definitions.hex_c5.hex_08.Def_WitnessIsolation_AffineCollapse_circuits


namespace L19

structure St where
  ok : Bool
  alive : Bool
  res : ℕ

def eV (c : ℕ) : ℕ := if c = 0 then 2 else c
def bW (c : ℕ) : ℕ := Nat.clog 2 (eV c + 1)
def pr (c : ℕ) : ℚ := if c = 0 then 3/4 else ((c+1 : ℕ) : ℚ) / 2 ^ Nat.clog 2 (c+1)

lemma pr_eq (c : ℕ) : pr c = ((eV c + 1 : ℕ) : ℚ) / 2 ^ bW c := by
  unfold pr bW eV; split_ifs with h
  · rw [show Nat.clog 2 (2+1) = 2 by decide]; norm_num
  · rfl

lemma eV_lt_pow (c : ℕ) : eV c + 1 ≤ 2 ^ bW c := Nat.le_pow_clog (by norm_num) _

def upd (c v : ℕ) (s : St) : St :=
  if c = 0 then ⟨decide (v < 2), decide (v = 2), v⟩
  else if s.alive then
    (if v = 0 then s else if v = 1 then ⟨true, false, c+1⟩ else ⟨s.ok, false, s.res⟩)
  else s

def step (K : ℕ) (cs : ℕ × St) (S : ℕ) : ℕ × St :=
  if cs.1 < K ∧ S % 2 ^ bW cs.1 ≤ eV cs.1 then (cs.1 + 1, upd cs.1 (S % 2 ^ bW cs.1) cs.2) else cs

def eta (K : ℕ) (c : ℕ) : ℕ → ℚ
  | 0 => if K ≤ c then 1 else 0
  | n+1 => if K ≤ c then 1 else pr c * eta K (c+1) n + (1 - pr c) * eta K c n

def Ef (h : St → ℚ) : ℕ → ℕ → St → ℚ
  | 0, _, s => h s
  | m+1, c, s => (1 / ((eV c + 1 : ℕ) : ℚ)) * ∑ v ∈ Finset.range (eV c + 1), Ef h m (c+1) (upd c v s)

def bval : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * bval l

def enc : ℕ → ℕ → List Bool
  | 0, _ => []
  | W+1, n => decide (n % 2 = 1) :: enc W (n / 2)

lemma enc_length (W n : ℕ) : (enc W n).length = W := by
  induction W generalizing n with
  | zero => rfl
  | succ W ih => simp [enc, ih]

lemma bval_enc (W n : ℕ) : bval (enc W n) = n % 2 ^ W := by
  induction W generalizing n with
  | zero => simp [enc, bval, Nat.mod_one]
  | succ W ih =>
    simp only [enc, bval, ih, pow_succ]
    rw [mul_comm (2^W) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

lemma bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons b l ih => simp only [bval, List.length_cons, pow_succ]; cases b <;> simp <;> omega

lemma enc_bval (l : List Bool) : enc l.length (bval l) = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.length_cons, enc, bval]
    have h1 : (b.toNat + 2 * bval l) / 2 = bval l := by cases b <;> simp <;> omega
    rw [h1, ih]; cases b <;> simp <;> omega

lemma eq_enc_of {l : List Bool} {W n : ℕ} (hl : l.length = W) (hv : bval l = n) : l = enc W n := by
  subst hl hv; exact (enc_bval l).symm

lemma sum_bits {M : Type*} [AddCommMonoid M] (W : ℕ) (G : ℕ → M) :
    ∑ a : Fin W → Bool, G (bval (List.ofFn a)) = ∑ S ∈ Finset.range (2 ^ W), G S := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hlt : ∀ a : Fin W → Bool, bval (List.ofFn a) < 2 ^ W := fun a => by
    simpa using bval_lt (List.ofFn a)
  apply Fintype.sum_bijective (fun a => (⟨bval (List.ofFn a), hlt a⟩ : Fin (2^W)))
  · rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp⟩
    intro a b hab
    simp only [Fin.mk.injEq] at hab
    apply List.ofFn_injective
    rw [← enc_bval (List.ofFn a), ← enc_bval (List.ofFn b), hab]; simp
  · intro a; rfl

lemma sum_mod {M : Type*} [AddCommMonoid M] (b m : ℕ) (G : ℕ → M) :
    ∑ S ∈ Finset.range (2 ^ b * m), G (S % 2 ^ b) = m • ∑ v ∈ Finset.range (2 ^ b), G v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, succ_nsmul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

lemma sum_mod' {M : Type*} [AddCommMonoid M] (b W : ℕ) (hb : b ≤ W) (G : ℕ → M) :
    ∑ S ∈ Finset.range (2 ^ W), G (S % 2 ^ b) = (2 ^ (W - b)) • ∑ v ∈ Finset.range (2 ^ b), G v := by
  rw [← sum_mod]; congr 2; rw [← pow_add]; congr 1; omega

def run (K : ℕ) (cs : ℕ × St) {n W : ℕ} (y : Fin n → Fin W → Bool) : ℕ × St :=
  (List.ofFn (fun t => bval (List.ofFn (y t)))).foldl (step K) cs

lemma run_K (K : ℕ) (s : St) {n W : ℕ} (y : Fin n → Fin W → Bool) : run K (K, s) y = (K, s) := by
  unfold run
  generalize (List.ofFn (fun t => bval (List.ofFn (y t)))) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [show step K (K, s) a = (K, s) by simp [step]]; exact ih

lemma run_succ (K : ℕ) (cs : ℕ × St) {n W : ℕ} (a : Fin W → Bool) (y : Fin n → Fin W → Bool) :
    run K cs (Fin.cons a y : Fin (n+1) → Fin W → Bool) = run K (step K cs (bval (List.ofFn a))) y := by
  unfold run; rw [List.ofFn_succ]; simp

theorem count (K W : ℕ) (hW : ∀ c < K, bW c ≤ W) (h : St → ℚ) :
    ∀ n c s, c ≤ K → ∑ y : Fin n → Fin W → Bool,
      (if (run K (c, s) y).1 = K then h (run K (c, s) y).2 else 0) =
      (2 ^ W) ^ n * eta K c n * Ef h (K - c) c s := by
  intro n
  induction n with
  | zero =>
    intro c s hc
    simp only [run, List.ofFn_zero, List.foldl_nil, Finset.univ_unique, Finset.sum_singleton,
      pow_zero, one_mul, eta]
    rcases Nat.lt_or_ge c K with h1 | h1
    · simp [show c ≠ K by omega, show ¬ K ≤ c by omega]
    · have : c = K := by omega
      subst this; simp [Ef]
  | succ n ih =>
    intro c s hc
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin W → Bool)).sum_comp, Fintype.sum_prod_type]
    have hce : ∀ (a : Fin W → Bool) (y : Fin n → Fin W → Bool),
        (Fin.consEquiv fun _ : Fin (n+1) => Fin W → Bool) (a, y) = Fin.cons a y := fun _ _ => rfl
    simp only [hce, run_succ]
    rcases Nat.lt_or_ge c K with h1 | h1
    swap
    · have : c = K := by omega
      subst this
      simp only [show ∀ S, step c (c, s) S = (c, s) by intro S; simp [step], run_K]
      simp [eta, Ef, Finset.card_univ, pow_succ]; ring
    have hb := hW c h1
    have he := eV_lt_pow c
    set b := bW c
    set e := eV c
    have key : ∀ S : ℕ, step K (c, s) S =
        if S % 2 ^ b ≤ e then (c+1, upd c (S % 2 ^ b) s) else (c, s) := by
      intro S; simp [step, h1, b, e]
    simp only [key]
    have inner : ∀ a : Fin W → Bool,
        (∑ y : Fin n → Fin W → Bool,
          if (run K (if bval (List.ofFn a) % 2 ^ b ≤ e then (c+1, upd c (bval (List.ofFn a) % 2 ^ b) s)
            else (c, s)) y).1 = K then
            h (run K (if bval (List.ofFn a) % 2 ^ b ≤ e then (c+1, upd c (bval (List.ofFn a) % 2 ^ b) s)
            else (c, s)) y).2 else 0) =
        (fun v : ℕ => if v ≤ e then (2^W)^n * eta K (c+1) n * Ef h (K - (c+1)) (c+1) (upd c v s)
          else (2^W)^n * eta K c n * Ef h (K - c) c s) (bval (List.ofFn a) % 2 ^ b) := by
      intro a
      simp only
      split_ifs
      · exact ih _ _ (by omega)
      · exact ih _ _ (by omega)
    rw [Finset.sum_congr rfl (fun a _ => inner a)]
    rw [sum_bits W (fun S => (fun v : ℕ => if v ≤ e then (2^W)^n * eta K (c+1) n *
      Ef h (K - (c+1)) (c+1) (upd c v s) else (2^W)^n * eta K c n * Ef h (K - c) c s) (S % 2 ^ b)),
      sum_mod' b W hb (fun v : ℕ => if v ≤ e then (2^W)^n * eta K (c+1) n *
      Ef h (K - (c+1)) (c+1) (upd c v s) else (2^W)^n * eta K c n * Ef h (K - c) c s)]
    have hsplit : 2 ^ b = (e + 1) + (2 ^ b - (e+1)) := by omega
    rw [hsplit, Finset.sum_range_add]
    have h2 : ∀ x ∈ Finset.range (2 ^ b - (e+1)), (if e + 1 + x ≤ e then (2^W)^n * eta K (c+1) n *
      Ef h (K - (c+1)) (c+1) (upd c (e+1+x) s) else (2^W)^n * eta K c n * Ef h (K - c) c s) =
        (2^W)^n * eta K c n * Ef h (K - c) c s := by
      intro x _; rw [if_neg (by omega)]
    have h3 : ∀ x ∈ Finset.range (e + 1), (if x ≤ e then (2^W)^n * eta K (c+1) n *
      Ef h (K - (c+1)) (c+1) (upd c x s) else (2^W)^n * eta K c n * Ef h (K - c) c s) =
        (2^W)^n * eta K (c+1) n * Ef h (K - (c+1)) (c+1) (upd c x s) := by
      intro x hx; rw [Finset.mem_range] at hx; rw [if_pos (by omega)]
    rw [Finset.sum_congr rfl h2, Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_range,
      ← Finset.mul_sum]
    have hK : K - c = (K - (c+1)) + 1 := by omega
    have hE : Ef h (K - c) c s = (1 / ((e + 1 : ℕ) : ℚ)) *
        ∑ v ∈ Finset.range (e + 1), Ef h (K - (c+1)) (c+1) (upd c v s) := by
      rw [hK]; rfl
    rw [hE]
    simp only [eta, show ¬ K ≤ c by omega, if_false, pr_eq]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    have hcast : ((2 ^ b - (e+1) : ℕ) : ℚ) = (2:ℚ)^b - (e+1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have hWb : (2:ℚ)^W = 2^(W-b) * 2^b := by rw [← pow_add]; congr 1; omega
    rw [hWb]; push_cast
    have : (2:ℚ)^b ≠ 0 := by positivity
    have : ((e:ℚ) + 1) ≠ 0 := by positivity
    field_simp
    ring

end L19


namespace L19

def hk (k : ℕ) (s : St) : ℚ := if s.ok = true ∧ s.res = k then 1 else 0

lemma Ef_dead (h : St → ℚ) : ∀ m c s, 1 ≤ c → s.alive = false → Ef h m c s = h s := by
  intro m
  induction m with
  | zero => intro c s _ _; rfl
  | succ m ih =>
    intro c s hc hs
    have hu : ∀ v, upd c v s = s := by intro v; simp [upd, show c ≠ 0 by omega, hs]
    simp only [Ef, hu]
    rw [Finset.sum_congr rfl (fun v _ => ih (c+1) s (by omega) hs)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : ((eV c + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp

lemma Ef_alive (k : ℕ) : ∀ m c ρ, 1 ≤ c →
    Ef (hk k) m c ⟨false, true, ρ⟩ = if c < k ∧ k ≤ c + m then (c.factorial : ℚ) / k.factorial else 0 := by
  intro m
  induction m with
  | zero =>
    intro c ρ hc
    simp only [Ef, hk]; rw [if_neg (by simp), if_neg (by omega)]
  | succ m ih =>
    intro c ρ hc
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
    have hev : eV (d+1) = d + 1 := by simp [eV]
    simp only [Ef, hev]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : upd (d+1) 0 ⟨false, true, ρ⟩ = ⟨false, true, ρ⟩ := by simp [upd]
    have h1 : upd (d+1) (0+1) ⟨false, true, ρ⟩ = ⟨true, false, d+1+1⟩ := by simp [upd]
    have h2 : ∀ i, upd (d+1) (i+1+1) ⟨false, true, ρ⟩ = ⟨false, false, ρ⟩ := by intro i; simp [upd]
    simp only [h0, h1, h2]
    rw [Ef_dead (hk k) m (d+1+1) ⟨false, false, ρ⟩ (by omega) rfl,
      Ef_dead (hk k) m (d+1+1) ⟨true, false, d+1+1⟩ (by omega) rfl, ih (d+1+1) ρ (by omega)]
    simp only [hk, Bool.false_eq_true, false_and, if_false, Finset.sum_const_zero, zero_add, true_and]
    have hf : ((d+1+1).factorial : ℚ) = (d+2) * (d+1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfp : ((d+1).factorial : ℚ) ≠ 0 := by positivity
    have hkp : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [hf]
    by_cases hk1 : d + 1 + 1 = k
    · subst hk1
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega), hf]
      field_simp; push_cast; ring
    · rw [if_neg hk1, zero_add]
      by_cases hk2 : d + 1 + 1 < k ∧ k ≤ d + 1 + 1 + m
      · rw [if_pos hk2, if_pos (by omega)]; push_cast; field_simp; ring
      · rw [if_neg hk2, if_neg (by omega)]; simp

lemma Ef_total (K k : ℕ) (hK : 1 ≤ K) (hk' : k ≤ K) :
    Ef (hk k) K 0 ⟨false, false, 0⟩ = 1 / (3 * (k.factorial : ℚ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hev : eV 0 = 2 := by simp [eV]
  simp only [Ef, hev]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have u0 : upd 0 0 ⟨false, false, 0⟩ = ⟨true, false, 0⟩ := by simp [upd]
  have u1 : upd 0 1 ⟨false, false, 0⟩ = ⟨true, false, 1⟩ := by simp [upd]
  have u2 : upd 0 2 ⟨false, false, 0⟩ = ⟨false, true, 2⟩ := by simp [upd]
  rw [u0, u1, u2, Ef_dead _ _ _ _ le_rfl rfl, Ef_dead _ _ _ _ le_rfl rfl, Ef_alive _ _ _ _ le_rfl]
  simp only [hk, true_and]
  have hkp : (k.factorial : ℚ) ≠ 0 := by positivity
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> norm_num
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp; ring

/-! eta -/

lemma pr_bounds (c : ℕ) : 1/2 ≤ pr c ∧ pr c ≤ 1 := by
  unfold pr
  split_ifs with h
  · norm_num
  · have hc2 : 1 < c + 1 := by omega
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (c+1)
    have h2 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hc2
    have h3 : 0 < Nat.clog 2 (c+1) := Nat.clog_pos (by norm_num) hc2
    have h4 : 2 ^ Nat.clog 2 (c+1) = 2 * 2 ^ (Nat.clog 2 (c+1)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h3).symm
    have hpos : (0:ℚ) < 2 ^ Nat.clog 2 (c+1) := by positivity
    constructor
    · rw [le_div_iff₀ hpos]
      have h5 : 2 ^ Nat.clog 2 (c+1) ≤ 2 * (c+1) := by rw [h4]; omega
      have : (2:ℚ) ^ Nat.clog 2 (c+1) ≤ 2 * ((c + 1 : ℕ) : ℚ) := by exact_mod_cast h5
      linarith
    · rw [div_le_one hpos]; exact_mod_cast h1

lemma eta_nonneg (K : ℕ) : ∀ n c, 0 ≤ eta K c n := by
  intro n; induction n with
  | zero => intro c; simp only [eta]; split_ifs <;> norm_num
  | succ n ih =>
    intro c; simp only [eta]; split_ifs
    · norm_num
    · have := pr_bounds c
      have := ih c; have := ih (c+1)
      have : 0 ≤ 1 - pr c := by linarith
      exact add_nonneg (mul_nonneg (by linarith) (ih (c+1))) (mul_nonneg this (ih c))

def mu (K c : ℕ) : ℚ := ∑ i ∈ Finset.Ico c K, 1 / pr i

lemma pr_pos (c : ℕ) : 0 < pr c := by have := pr_bounds c; linarith

lemma mu_succ (K c : ℕ) (h : c < K) : mu K c = 1 / pr c + mu K (c+1) := by
  unfold mu; rw [Finset.sum_eq_sum_Ico_succ_bot h]

lemma mu_nonneg (K c : ℕ) : 0 ≤ mu K c := by
  unfold mu; apply Finset.sum_nonneg; intro i _; have := pr_pos i; positivity

lemma eta_bound (K : ℕ) : ∀ n c, 1 - eta K c n ≤ mu K c / (n + 1) := by
  intro n; induction n with
  | zero =>
    intro c; simp only [eta]
    split_ifs with h
    · have := mu_nonneg K c; simp; positivity
    · rw [mu_succ K c (by omega)]
      have := mu_nonneg K (c+1); have := pr_bounds c; have := pr_pos c
      have : 1 ≤ 1 / pr c := by rw [le_div_iff₀ (pr_pos c)]; linarith
      push_cast; linarith
  | succ n ih =>
    intro c; simp only [eta]
    split_ifs with h
    · have := mu_nonneg K c; simp; positivity
    · have hp := pr_bounds c; have hpp := pr_pos c
      have e1 := ih (c+1); have e2 := ih c
      have hmu := mu_succ K c (by omega)
      have hn : (0:ℚ) < (n:ℚ) + 1 := by positivity
      -- 1 - eta = p (1 - eta') + q (1 - eta)
      have step1 : 1 - (pr c * eta K (c+1) n + (1 - pr c) * eta K c n) ≤
          (mu K c - 1) / (n + 1) := by
        have a1 : pr c * (1 - eta K (c+1) n) ≤ pr c * (mu K (c+1) / (n+1)) :=
          mul_le_mul_of_nonneg_left e1 hpp.le
        have a2 : (1 - pr c) * (1 - eta K c n) ≤ (1 - pr c) * (mu K c / (n+1)) :=
          mul_le_mul_of_nonneg_left e2 (by linarith)
        have : pr c * (mu K (c+1) / (n+1)) + (1 - pr c) * (mu K c / (n+1)) = (mu K c - 1) / (n+1) := by
          rw [hmu]; field_simp; ring
        nlinarith
      push_cast
      by_cases hm : mu K c ≤ n + 2
      · calc _ ≤ (mu K c - 1) / (n + 1) := step1
          _ ≤ mu K c / (n + 1 + 1) := by
            rw [div_le_div_iff₀ hn (by positivity)]; nlinarith
      · have := eta_nonneg K n (c+1); have := eta_nonneg K n c
        have h1 : 1 ≤ mu K c / (n + 1 + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
        have : 0 ≤ pr c * eta K (c+1) n + (1 - pr c) * eta K c n := by
          have : 0 ≤ 1 - pr c := by linarith
          exact add_nonneg (mul_nonneg (by linarith) (by assumption)) (mul_nonneg this (by assumption))
        linarith

lemma mu_le (K : ℕ) : mu K 0 ≤ 2 * K := by
  unfold mu
  calc _ ≤ ∑ i ∈ Finset.Ico 0 K, (2:ℚ) := by
        apply Finset.sum_le_sum; intro i _
        have := pr_bounds i; have := pr_pos i
        rw [div_le_iff₀ (pr_pos i)]; linarith
    _ = 2 * K := by simp; ring

lemma eta_ge (K : ℕ) (hK : 1 ≤ K) : (3/4 : ℚ) ≤ eta K 0 (8 * K) := by
  have h1 := eta_bound K (8*K) 0
  have h2 := mu_le K
  have hK' : (1:ℚ) ≤ K := by exact_mod_cast hK
  push_cast at h1
  have : mu K 0 / (8 * K + 1) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-! box identity -/

lemma eta_first (K c : ℕ) (h : c < K) : ∀ n, eta K c n =
    ∑ a ∈ Finset.range n, pr c * (1 - pr c) ^ a * eta K (c+1) (n - 1 - a) := by
  intro n; induction n with
  | zero => simp [eta]; omega
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [eta, show ¬ K ≤ c by omega, if_false]
    rw [ih, Finset.mul_sum]
    simp only [pow_zero, mul_one, show n + 1 - 1 - 0 = n by omega]
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro a ha
    rw [show n + 1 - 1 - (a+1) = n - 1 - a by omega]; ring

lemma sum_fin_ite (N n : ℕ) (hn : n ≤ N + 1) (F : ℕ → ℚ) :
    ∑ a : Fin (N+1), (if (a:ℕ) < n then F a else 0) = ∑ a ∈ Finset.range n, F a := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if a < n then F a else 0)]
  rw [show N + 1 = n + (N + 1 - n) by omega, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun a ha => if_pos (Finset.mem_range.mp ha))]
  rw [Finset.sum_congr rfl (fun a _ => if_neg (by omega))]; simp

lemma eta_box (K N : ℕ) : ∀ j, j ≤ K → ∀ n, n ≤ N + 1 →
    eta K (K - j) n = ∑ f : Fin j → Fin (N+1),
      if j + ∑ i, (f i : ℕ) ≤ n then ∏ i : Fin j, pr (K - j + (i:ℕ)) * (1 - pr (K - j + (i:ℕ))) ^ (f i : ℕ)
        else 0 := by
  intro j
  induction j with
  | zero =>
    intro _ n _
    simp only [Nat.sub_zero, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, Finset.prod_empty, zero_add, zero_le, if_true]
    cases n <;> simp [eta]
  | succ j ih =>
    intro hj n hn
    have hc : K - (j+1) < K := by omega
    rw [eta_first K _ hc n]
    rw [← (Fin.consEquiv (fun _ : Fin (j+1) => Fin (N+1))).sum_comp, Fintype.sum_prod_type]
    have hce : ∀ (a : Fin (N+1)) (g : Fin j → Fin (N+1)),
        (Fin.consEquiv fun _ : Fin (j+1) => Fin (N+1)) (a, g) = Fin.cons a g := fun _ _ => rfl
    have hsum : ∀ (a : Fin (N+1)) (g : Fin j → Fin (N+1)),
        ∑ i : Fin (j+1), ((Fin.cons a g : Fin (j+1) → Fin (N+1)) i : ℕ) = a + ∑ i, (g i : ℕ) := by
      intro a g; rw [Fin.sum_univ_succ]; simp
    have hprod : ∀ (a : Fin (N+1)) (g : Fin j → Fin (N+1)),
        ∏ i : Fin (j+1), pr (K - (j+1) + (i:ℕ)) * (1 - pr (K - (j+1) + (i:ℕ))) ^
          ((Fin.cons a g : Fin (j+1) → Fin (N+1)) i : ℕ) =
        pr (K - (j+1)) * (1 - pr (K - (j+1))) ^ (a:ℕ) *
          ∏ i : Fin j, pr (K - (j+1) + ((i:ℕ) + 1)) * (1 - pr (K - (j+1) + ((i:ℕ)+1))) ^ (g i : ℕ) := by
      intro a g; rw [Fin.prod_univ_succ]; simp
    simp only [hce, hsum, hprod]
    have hidx : ∀ i : ℕ, K - (j+1) + (i + 1) = K - j + i := by intro i; omega
    have hK1 : K - (j+1) + 1 = K - j := by omega
    simp only [hidx]
    have : ∀ a : Fin (N+1), (∑ g : Fin j → Fin (N+1),
        if j + 1 + ((a:ℕ) + ∑ i, (g i : ℕ)) ≤ n then
          pr (K - (j+1)) * (1 - pr (K - (j+1))) ^ (a:ℕ) *
            ∏ i : Fin j, pr (K - j + i) * (1 - pr (K - j + i)) ^ (g i : ℕ) else 0) =
        if (a:ℕ) < n then pr (K - (j+1)) * (1 - pr (K - (j+1))) ^ (a:ℕ) *
          eta K (K - (j+1) + 1) (n - 1 - a) else 0 := by
      intro a
      split_ifs with ha
      · rw [hK1, ih (by omega) (n - 1 - a) (by omega), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro g _
        by_cases hg : j + ∑ i, (g i : ℕ) ≤ n - 1 - a
        · rw [if_pos (by omega), if_pos hg]
        · rw [if_neg (by omega), if_neg hg, mul_zero]
      · apply Finset.sum_eq_zero; intro g _; rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl (fun a _ => this a)]
    rw [sum_fin_ite N n hn (fun a => pr (K - (j+1)) * (1 - pr (K - (j+1))) ^ a *
          eta K (K - (j+1) + 1) (n - 1 - a))]
    rw [hK1]; simp

open ConstOverheadCompile.Main.Supplement.AppendixModels in
lemma samplerEta_eq (K : ℕ) : samplerEta K = eta K 0 (8 * K) := by
  rw [show eta K 0 (8*K) = eta K (K - K) (8*K) by simp, eta_box K (8*K) K le_rfl (8*K) (by omega)]
  unfold samplerEta
  apply Finset.sum_congr rfl; intro f _
  simp only [Nat.sub_self, zero_add]
  split_ifs
  · apply Finset.prod_congr rfl; intro i _; rfl
  · rfl

end L19


namespace L19
open WitnessIsolation.AffineCollapse

section Lib
variable (r : ℕ)

def vals {r : ℕ} (x : Bits r) (gs : List Gate) : List Bool :=
  gs.foldl (fun a g => a ++ [g.value a]) (List.ofFn x)

lemma foldl_prefix (gs : List Gate) : ∀ (init : List Bool),
    ∃ u, gs.foldl (fun a g => a ++ [g.value a]) init = init ++ u ∧ u.length = gs.length := by
  induction gs with
  | nil => intro init; exact ⟨[], by simp, rfl⟩
  | cons g gs ih =>
    intro init
    obtain ⟨u, hu, hl⟩ := ih (init ++ [g.value init])
    exact ⟨[g.value init] ++ u, by simp [hu], by simp [hl]⟩

lemma vals_length {r : ℕ} (x : Bits r) (gs : List Gate) : (vals x gs).length = r + gs.length := by
  obtain ⟨u, hu, hl⟩ := foldl_prefix gs (List.ofFn x)
  simp [vals, hu, hl]

def rd {r : ℕ} (x : Bits r) (gs : List Gate) (w : ℕ) : Bool := (vals x gs).getD w false

def Vd (gs : List Gate) : Prop := ∀ i g, gs[i]? = some g → ∀ j ∈ g.refs, j < r + i

def Ext (gs gs' : List Gate) : Prop := (∃ t, gs' = gs ++ t) ∧ (Vd r gs → Vd r gs')

lemma Ext.refl (gs : List Gate) : Ext r gs gs := ⟨⟨[], by simp⟩, id⟩

lemma Ext.trans {a b c : List Gate} (h1 : Ext r a b) (h2 : Ext r b c) : Ext r a c :=
  ⟨by obtain ⟨t1, rfl⟩ := h1.1; obtain ⟨t2, rfl⟩ := h2.1; exact ⟨t1 ++ t2, by simp⟩,
   fun h => h2.2 (h1.2 h)⟩

lemma Ext.len {a b : List Gate} (h : Ext r a b) : a.length ≤ b.length := by
  obtain ⟨t, rfl⟩ := h.1; simp

lemma rd_pre {r : ℕ} {gs gs' : List Gate} (h : ∃ t, gs' = gs ++ t) {w : ℕ} (hw : w < r + gs.length)
    (x : Bits r) : rd x gs' w = rd x gs w := by
  obtain ⟨t, rfl⟩ := h
  unfold rd vals; rw [List.foldl_append]
  obtain ⟨u, hu, _⟩ := foldl_prefix t (List.foldl (fun a g => a ++ [g.value a]) (List.ofFn x) gs)
  rw [hu, List.getD_append]
  have := vals_length x gs; unfold vals at this; omega

lemma rd_ext {r : ℕ} {gs gs' : List Gate} (h : Ext r gs gs') {w : ℕ} (hw : w < r + gs.length)
    (x : Bits r) : rd x gs' w = rd x gs w := rd_pre h.1 hw x

lemma rd_input {r : ℕ} (x : Bits r) (gs : List Gate) (w : ℕ) (hw : w < r) :
    rd x gs w = x ⟨w, hw⟩ := by
  have : rd x gs w = rd x [] w := rd_pre (r := r) ⟨gs, (List.nil_append gs).symm⟩ (by simpa using hw) x
  rw [this]; simp [rd, vals, List.getD_eq_getElem?_getD, hw]

def emit (gs : List Gate) (g : Gate) : List Gate × ℕ := (gs ++ [g], r + gs.length)

def OkW (gs : List Gate) (w : ℕ) : Prop := w < r + gs.length

lemma OkW.mono {r : ℕ} {gs gs' : List Gate} (h : Ext r gs gs') {w : ℕ} (hw : OkW r gs w) :
    OkW r gs' w := by unfold OkW at *; have := h.len; omega

/-- one-output spec, semantics read in any extension -/
def S1 (gs : List Gate) (p : List Gate × ℕ) (k : ℕ) (f : (ℕ → Bool) → Bool) : Prop :=
  Ext r gs p.1 ∧ OkW r p.1 p.2 ∧ p.1.length ≤ gs.length + k ∧
    ∀ G, Ext r p.1 G → ∀ x : Bits r, rd x G p.2 = f (rd x G)

/-- list-output spec -/
def SL (gs : List Gate) (p : List Gate × List ℕ) (k : ℕ) (f : (ℕ → Bool) → List Bool) : Prop :=
  Ext r gs p.1 ∧ (∀ w ∈ p.2, OkW r p.1 w) ∧ p.1.length ≤ gs.length + k ∧
    ∀ G, Ext r p.1 G → ∀ x : Bits r, p.2.map (rd x G) = f (rd x G)

lemma emit_spec (gs : List Gate) (g : Gate) (hg : ∀ j ∈ g.refs, j < r + gs.length) :
    Ext r gs (emit r gs g).1 ∧ OkW r (emit r gs g).1 (emit r gs g).2 ∧
    ∀ x : Bits r, rd x (emit r gs g).1 (emit r gs g).2 = g.value (vals x gs) := by
  refine ⟨⟨⟨[g], rfl⟩, ?_⟩, ?_, ?_⟩
  · intro hv i g' hi j hj
    simp only [emit] at hi
    rcases Nat.lt_or_ge i gs.length with h | h
    · rw [List.getElem?_append_left h] at hi; exact hv i g' hi j hj
    · have : i = gs.length := by
        have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      subst this
      rw [List.getElem?_concat_length] at hi; cases hi; have := hg j hj; omega
  · simp [OkW, emit]
  · intro x
    simp only [emit, rd, vals, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [List.getD_append_right]
    · have := vals_length x gs; unfold vals at this; rw [this]; simp
    · have := vals_length x gs; unfold vals at this; omega

abbrev gNot (gs : List Gate) (a : ℕ) := emit r gs (.neg a)
abbrev gAnd (gs : List Gate) (a b : ℕ) := emit r gs (.conj a b)
abbrev gOr (gs : List Gate) (a b : ℕ) := emit r gs (.disj a b)
abbrev gConst (gs : List Gate) (b : Bool) := emit r gs (.const b)

variable {r}

lemma emit_len (gs : List Gate) (g : Gate) : (emit r gs g).1.length = gs.length + 1 := by simp [emit]

lemma gNot_spec {gs : List Gate} {a : ℕ} (ha : OkW r gs a) :
    S1 r gs (gNot r gs a) 1 (fun ρ => !ρ a) := by
  obtain ⟨e, o, s⟩ := emit_spec r gs (.neg a) (by simp [Gate.refs]; exact ha)
  refine ⟨e, o, (emit_len _ _).le, fun G hG x => ?_⟩
  rw [rd_ext hG o, s]; beta_reduce; rw [rd_ext (e.trans r hG) ha]; rfl

lemma gAnd_spec {gs : List Gate} {a b : ℕ} (ha : OkW r gs a) (hb : OkW r gs b) :
    S1 r gs (gAnd r gs a b) 1 (fun ρ => ρ a && ρ b) := by
  obtain ⟨e, o, s⟩ := emit_spec r gs (.conj a b) (by simp [Gate.refs]; exact ⟨ha, hb⟩)
  refine ⟨e, o, (emit_len _ _).le, fun G hG x => ?_⟩
  rw [rd_ext hG o, s]; beta_reduce; rw [rd_ext (e.trans r hG) ha, rd_ext (e.trans r hG) hb]; rfl

lemma gOr_spec {gs : List Gate} {a b : ℕ} (ha : OkW r gs a) (hb : OkW r gs b) :
    S1 r gs (gOr r gs a b) 1 (fun ρ => ρ a || ρ b) := by
  obtain ⟨e, o, s⟩ := emit_spec r gs (.disj a b) (by simp [Gate.refs]; exact ⟨ha, hb⟩)
  refine ⟨e, o, (emit_len _ _).le, fun G hG x => ?_⟩
  rw [rd_ext hG o, s]; beta_reduce; rw [rd_ext (e.trans r hG) ha, rd_ext (e.trans r hG) hb]; rfl

lemma gConst_spec (gs : List Gate) (b : Bool) :
    S1 r gs (gConst r gs b) 1 (fun _ => b) := by
  obtain ⟨e, o, s⟩ := emit_spec r gs (.const b) (by simp [Gate.refs])
  refine ⟨e, o, (emit_len _ _).le, fun G hG x => ?_⟩
  rw [rd_ext hG o, s]; rfl

lemma S1.weaken {gs : List Gate} {p : List Gate × ℕ} {k k' : ℕ} {f : (ℕ → Bool) → Bool}
    (h : S1 r gs p k f) (hk : k ≤ k') : S1 r gs p k' f :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2⟩

lemma SL.weaken {gs : List Gate} {p : List Gate × List ℕ} {k k' : ℕ} {f : (ℕ → Bool) → List Bool}
    (h : SL r gs p k f) (hk : k ≤ k') : SL r gs p k' f :=
  ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2⟩

/-! xor and mux -/
variable (r)
def gXor (gs : List Gate) (a b : ℕ) : List Gate × ℕ :=
  let p1 := gOr r gs a b
  let p2 := gAnd r p1.1 a b
  let p3 := gNot r p2.1 p2.2
  gAnd r p3.1 p1.2 p3.2

def gMux (gs : List Gate) (s a b : ℕ) : List Gate × ℕ :=
  let p1 := gNot r gs s
  let p2 := gAnd r p1.1 s a
  let p3 := gAnd r p2.1 p1.2 b
  gOr r p3.1 p2.2 p3.2
variable {r}

lemma gXor_spec {gs : List Gate} {a b : ℕ} (ha : OkW r gs a) (hb : OkW r gs b) :
    S1 r gs (gXor r gs a b) 4 (fun ρ => xor (ρ a) (ρ b)) := by
  obtain ⟨e1, o1, l1, s1⟩ := gOr_spec ha hb
  obtain ⟨e2, o2, l2, s2⟩ := gAnd_spec (ha.mono e1) (hb.mono e1)
  obtain ⟨e3, o3, l3, s3⟩ := gNot_spec o2
  obtain ⟨e4, o4, l4, s4⟩ := gAnd_spec (o1.mono (e2.trans r e3)) o3
  refine ⟨e1.trans r (e2.trans r (e3.trans r e4)), o4, by simp only [gXor]; omega, ?_⟩
  intro G hG x
  have h3 := e4.trans r hG; have h2 := e3.trans r h3; have h1 := e2.trans r h2
  simp only [gXor]; simp only [s4 G hG, s3 G h3, s2 G h2, s1 G h1]
  cases rd x G a <;> cases rd x G b <;> rfl

lemma gMux_spec {gs : List Gate} {s a b : ℕ} (hs : OkW r gs s) (ha : OkW r gs a) (hb : OkW r gs b) :
    S1 r gs (gMux r gs s a b) 4 (fun ρ => if ρ s then ρ a else ρ b) := by
  obtain ⟨e1, o1, l1, s1⟩ := gNot_spec hs
  obtain ⟨e2, o2, l2, s2⟩ := gAnd_spec (hs.mono e1) (ha.mono e1)
  obtain ⟨e3, o3, l3, s3⟩ := gAnd_spec (o1.mono e2) (hb.mono (e1.trans r e2))
  obtain ⟨e4, o4, l4, s4⟩ := gOr_spec (o2.mono e3) o3
  refine ⟨e1.trans r (e2.trans r (e3.trans r e4)), o4, by simp only [gMux]; omega, ?_⟩
  intro G hG x
  have h3 := e4.trans r hG; have h2 := e3.trans r h3; have h1 := e2.trans r h2
  simp only [gMux]; simp only [s4 G hG, s3 G h3, s2 G h2, s1 G h1]
  cases rd x G s <;> simp

end Lib
end L19


namespace L19
open WitnessIsolation.AffineCollapse

def pSor : List Bool → List Bool
  | [] => []
  | a :: l => (a || l.any id) :: pSor l

def pLt : Bool → List Bool → List Bool → Bool
  | acc, a :: as, b :: bs => pLt ((!a && b) || (!(xor a b) && acc)) as bs
  | acc, _, _ => acc

def pInc : Bool → List Bool → List Bool
  | _, [] => []
  | c, a :: as => xor a c :: pInc (a && c) as

section
variable (r : ℕ)

def cAny (gs : List Gate) : List ℕ → List Gate × ℕ
  | [] => gConst r gs false
  | a :: l => let p := cAny gs l; gOr r p.1 a p.2

def cMap2 (op : List Gate → ℕ → ℕ → List Gate × ℕ) : List Gate → List ℕ → List ℕ → List Gate × List ℕ
  | gs, a :: as, b :: bs => let p := op gs a b; let q := cMap2 op p.1 as bs; (q.1, p.2 :: q.2)
  | gs, _, _ => (gs, [])

def cSor (gs : List Gate) : List ℕ → List Gate × List ℕ
  | [] => (gs, [])
  | a :: l =>
    let q := cSor gs l
    match q.2 with
    | [] => (q.1, [a])
    | w :: _ => let p := gOr r q.1 a w; (p.1, p.2 :: q.2)

def cLtBit (gs : List Gate) (acc a b : ℕ) : List Gate × ℕ :=
  let p1 := gNot r gs a
  let p2 := gAnd r p1.1 p1.2 b
  let p3 := gXor r p2.1 a b
  let p4 := gNot r p3.1 p3.2
  let p5 := gAnd r p4.1 p4.2 acc
  gOr r p5.1 p2.2 p5.2

def cLt : List Gate → ℕ → List ℕ → List ℕ → List Gate × ℕ
  | gs, acc, a :: as, b :: bs => let p := cLtBit r gs acc a b; cLt p.1 p.2 as bs
  | gs, acc, _, _ => (gs, acc)

def cInc : List Gate → ℕ → List ℕ → List Gate × List ℕ
  | gs, _, [] => (gs, [])
  | gs, cin, a :: as =>
    let s := gXor r gs a cin
    let c := gAnd r s.1 a cin
    let q := cInc c.1 c.2 as
    (q.1, s.2 :: q.2)
end

variable {r : ℕ}

def OkL (r : ℕ) (gs : List Gate) (l : List ℕ) : Prop := ∀ w ∈ l, OkW r gs w

lemma OkL.mono {gs gs' : List Gate} (h : Ext r gs gs') {l : List ℕ} (hl : OkL r gs l) : OkL r gs' l :=
  fun w hw => (hl w hw).mono h

lemma OkL.cons {gs : List Gate} {a : ℕ} {l : List ℕ} (h : OkL r gs (a :: l)) :
    OkW r gs a ∧ OkL r gs l :=
  ⟨h a (by simp), fun w hw => h w (by simp [hw])⟩

lemma map_ext_eq {gs G : List Gate} (h : Ext r gs G) {l : List ℕ} (hl : OkL r gs l) (x : Bits r) :
    l.map (rd x G) = l.map (rd x gs) := by
  apply List.map_congr_left; intro w hw; exact rd_ext h (hl w hw) x

lemma cAny_spec (gs : List Gate) (l : List ℕ) (hl : OkL r gs l) :
    S1 r gs (cAny r gs l) (l.length + 1) (fun ρ => (l.map ρ).any id) := by
  induction l with
  | nil =>
    obtain ⟨e, o, k, s⟩ := gConst_spec (r := r) gs false
    refine ⟨e, o, by simpa [cAny] using k, fun G hG x => ?_⟩
    simp only [cAny]; rw [s G hG x]; simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := hl.cons
    obtain ⟨e1, o1, k1, s1⟩ := ih hl'
    obtain ⟨e2, o2, k2, s2⟩ := gOr_spec (ha.mono e1) o1
    refine ⟨e1.trans r e2, o2, by simp only [cAny, List.length_cons]; omega, fun G hG x => ?_⟩
    simp only [cAny]; rw [s2 G hG x]; simp only [s1 G (e2.trans r hG) x]; simp

lemma cMap2_spec (op : List Gate → ℕ → ℕ → List Gate × ℕ) (k m : ℕ)
    (F : (ℕ → Bool) → Bool → Bool → Bool)
    (hop : ∀ gs, m ≤ gs.length → ∀ a b, OkW r gs a → OkW r gs b →
      S1 r gs (op gs a b) k (fun ρ => F ρ (ρ a) (ρ b))) :
    ∀ (as bs : List ℕ) (gs : List Gate), m ≤ gs.length → OkL r gs as → OkL r gs bs →
      as.length = bs.length →
    SL r gs (cMap2 op gs as bs) (k * as.length)
      (fun ρ => List.zipWith (F ρ) (as.map ρ) (bs.map ρ)) := by
  intro as
  induction as with
  | nil =>
    intro bs gs _ _ _ hlen
    cases bs with
    | nil => exact ⟨Ext.refl r gs, by simp [cMap2], by simp [cMap2], fun G hG x => by simp [cMap2]⟩
    | cons => simp at hlen
  | cons a as ih =>
    intro bs gs hm ha hb hlen
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨ha1, ha2⟩ := ha.cons
      obtain ⟨hb1, hb2⟩ := hb.cons
      obtain ⟨e1, o1, k1, s1⟩ := hop gs hm a b ha1 hb1
      obtain ⟨e2, o2, k2, s2⟩ := ih bs _ (le_trans hm e1.len) (ha2.mono e1) (hb2.mono e1)
        (by simpa using hlen)
      refine ⟨e1.trans r e2, ?_, ?_, fun G hG x => ?_⟩
      · intro w hw; simp only [cMap2, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact o1.mono e2
        · exact o2 w hw
      · simp only [cMap2, List.length_cons]; rw [Nat.mul_succ]; omega
      · simp only [cMap2, List.map_cons, List.zipWith_cons_cons]
        rw [s1 G (e2.trans r hG) x, s2 G hG x]

lemma cMap2_length (op : List Gate → ℕ → ℕ → List Gate × ℕ) : ∀ (as bs : List ℕ) (gs : List Gate),
    (cMap2 op gs as bs).2.length = min as.length bs.length := by
  intro as; induction as with
  | nil => intro bs gs; simp [cMap2]
  | cons a as ih =>
    intro bs gs; cases bs with
    | nil => simp [cMap2]
    | cons b bs => simp [cMap2, ih]

lemma cInc_length : ∀ (as : List ℕ) (gs : List Gate) (cin : ℕ), (cInc r gs cin as).2.length = as.length := by
  intro as; induction as with
  | nil => intro gs cin; simp [cInc]
  | cons a as ih => intro gs cin; simp [cInc, ih]

lemma OkW.le {gs gs' : List Gate} (h : gs.length ≤ gs'.length) {w : ℕ} (hw : OkW r gs w) :
    OkW r gs' w := by unfold OkW at *; omega

lemma OkL.le {gs gs' : List Gate} (h : gs.length ≤ gs'.length) {l : List ℕ} (hl : OkL r gs l) :
    OkL r gs' l := fun w hw => (hl w hw).le h

lemma pSor_length (l : List Bool) : (pSor l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pSor, ih]

lemma cSor_spec (gs : List Gate) (l : List ℕ) (hl : OkL r gs l) :
    SL r gs (cSor r gs l) l.length (fun ρ => pSor (l.map ρ)) ∧ (cSor r gs l).2.length = l.length := by
  induction l with
  | nil => exact ⟨⟨Ext.refl r gs, by simp [cSor], by simp [cSor], fun G hG x => by simp [cSor, pSor]⟩,
      by simp [cSor]⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := hl.cons
    obtain ⟨⟨e1, o1, k1, s1⟩, hlen⟩ := ih hl'
    simp only [cSor]
    generalize hq : cSor r gs l = q at e1 o1 k1 s1 hlen
    rcases q with ⟨q1, q2⟩
    cases q2 with
    | nil =>
      simp only at hlen ⊢
      have : l = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst this
      refine ⟨⟨e1, by simpa using ha.mono e1, by simp at k1 ⊢; omega, fun G hG x => by simp [pSor]⟩,
        by simp⟩
    | cons w ws =>
      simp only at hlen e1 o1 k1 s1 ⊢
      have hw : OkW r q1 w := o1 w (by simp)
      obtain ⟨e2, o2, k2, s2⟩ := gOr_spec (ha.mono e1) hw
      refine ⟨⟨e1.trans r e2, ?_, by simp at k1 k2 ⊢; omega, fun G hG x => ?_⟩, by simp [hlen]⟩
      · intro v hv; simp only [List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact o2
        · exact (o1 v (by simp [hv])).mono e2
      · have hs := s1 G (e2.trans r hG) x
        simp only [List.map_cons] at hs ⊢
        rw [s2 G hG x]
        cases l with
        | nil => simp at hlen
        | cons b l =>
          simp only [List.map_cons, pSor] at hs ⊢
          simp only [List.cons.injEq] at hs
          simp [pSor, hs.1, hs.2]

lemma cLtBit_spec (gs : List Gate) (acc a b : ℕ) (hc : OkW r gs acc) (ha : OkW r gs a)
    (hb : OkW r gs b) :
    S1 r gs (cLtBit r gs acc a b) 9 (fun ρ => (!ρ a && ρ b) || (!(xor (ρ a) (ρ b)) && ρ acc)) := by
  obtain ⟨e1, o1, k1, s1⟩ := gNot_spec ha
  obtain ⟨e2, o2, k2, s2⟩ := gAnd_spec o1 (hb.mono e1)
  obtain ⟨e3, o3, k3, s3⟩ := gXor_spec (ha.mono (e1.trans r e2)) (hb.mono (e1.trans r e2))
  obtain ⟨e4, o4, k4, s4⟩ := gNot_spec o3
  obtain ⟨e5, o5, k5, s5⟩ := gAnd_spec o4 (hc.mono (e1.trans r (e2.trans r (e3.trans r e4))))
  obtain ⟨e6, o6, k6, s6⟩ := gOr_spec (o2.mono (e3.trans r (e4.trans r e5))) o5
  refine ⟨e1.trans r (e2.trans r (e3.trans r (e4.trans r (e5.trans r e6)))), o6,
    by simp only [cLtBit]; omega, fun G hG x => ?_⟩
  have h5 := e6.trans r hG; have h4 := e5.trans r h5; have h3 := e4.trans r h4
  have h2 := e3.trans r h3; have h1 := e2.trans r h2
  simp only [cLtBit, s6 G hG, s5 G h5, s4 G h4, s3 G h3, s2 G h2, s1 G h1]

lemma cLt_spec : ∀ (as bs : List ℕ) (gs : List Gate) (acc : ℕ), OkW r gs acc → OkL r gs as →
    OkL r gs bs → S1 r gs (cLt r gs acc as bs) (9 * as.length)
      (fun ρ => pLt (ρ acc) (as.map ρ) (bs.map ρ)) := by
  intro as
  induction as with
  | nil => intro bs gs acc hc _ _; exact ⟨Ext.refl r gs, hc, by simp [cLt], fun G hG x => by simp [cLt, pLt]⟩
  | cons a as ih =>
    intro bs gs acc hc ha hb
    cases bs with
    | nil => exact ⟨Ext.refl r gs, hc, by simp [cLt], fun G hG x => by simp [cLt, pLt]⟩
    | cons b bs =>
      obtain ⟨ha1, ha2⟩ := ha.cons
      obtain ⟨hb1, hb2⟩ := hb.cons
      obtain ⟨e1, o1, k1, s1⟩ := cLtBit_spec gs acc a b hc ha1 hb1
      obtain ⟨e2, o2, k2, s2⟩ := ih bs _ _ o1 (ha2.mono e1) (hb2.mono e1)
      refine ⟨e1.trans r e2, o2, by simp only [cLt, List.length_cons]; rw [Nat.mul_succ]; omega,
        fun G hG x => ?_⟩
      simp only [cLt, List.map_cons, pLt]
      simp only [s2 G hG x, s1 G (e2.trans r hG) x]

lemma cInc_spec : ∀ (as : List ℕ) (gs : List Gate) (cin : ℕ), OkW r gs cin → OkL r gs as →
    SL r gs (cInc r gs cin as) (5 * as.length) (fun ρ => pInc (ρ cin) (as.map ρ)) := by
  intro as
  induction as with
  | nil => intro gs cin _ _; exact ⟨Ext.refl r gs, by simp [cInc], by simp [cInc], fun G hG x => by simp [cInc, pInc]⟩
  | cons a as ih =>
    intro gs cin hc ha
    obtain ⟨ha1, ha2⟩ := ha.cons
    obtain ⟨e1, o1, k1, s1⟩ := gXor_spec ha1 hc
    obtain ⟨e2, o2, k2, s2⟩ := gAnd_spec (ha1.mono e1) (hc.mono e1)
    obtain ⟨e3, o3, k3, s3⟩ := ih _ _ o2 (ha2.mono (e1.trans r e2))
    refine ⟨e1.trans r (e2.trans r e3), ?_, ?_, fun G hG x => ?_⟩
    · intro w hw; simp only [cInc, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact o1.mono (e2.trans r e3)
      · exact o3 w hw
    · simp only [cInc, List.length_cons]; rw [Nat.mul_succ]; omega
    · simp only [cInc, List.map_cons, pInc]
      simp only [s1 G (e2.trans r (e3.trans r hG)) x, s3 G hG x, s2 G (e3.trans r hG) x]

end L19


namespace L19

lemma any_eq (l : List Bool) : l.any id = decide (bval l ≠ 0) := by
  induction l with
  | nil => simp [bval]
  | cons b l ih => simp only [List.any_cons, ih, bval]; cases b <;> simp

lemma clog_step (a E : ℕ) (ha : a ≤ 1) (hE : 1 ≤ E) :
    Nat.clog 2 (a + 2 * E + 1) = Nat.clog 2 (E + 1) + 1 := by
  rw [Nat.clog_of_two_le (by norm_num) (by omega)]
  congr 2; omega

lemma mod_two_mul (s y k : ℕ) (hs : s ≤ 1) : (s + 2 * y) % 2 ^ (k+1) = s + 2 * (y % 2 ^ k) := by
  rw [pow_succ, mul_comm (2^k) 2, Nat.mod_mul]
  congr 2
  · omega
  · congr 1; omega

def andL (A B : List Bool) : List Bool := List.zipWith (· && ·) A B
def muxL (s : Bool) (A B : List Bool) : List Bool := List.zipWith (fun p q => if s then p else q) A B

lemma muxL_eq (s : Bool) (A B : List Bool) (h : A.length = B.length) : muxL s A B = if s then A else B := by
  unfold muxL
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B => simp only [List.zipWith_cons_cons]; rw [ih B (by simpa using h)]; cases s <;> simp

lemma andL_length (A B : List Bool) : (andL A B).length = min A.length B.length := by simp [andL]

lemma mask_eq (e : List Bool) : ∀ S : List Bool, S.length = e.length →
    bval (andL S (pSor e)) = bval S % 2 ^ (Nat.clog 2 (bval e + 1)) := by
  induction e with
  | nil => intro S hS; cases S <;> simp_all [andL, pSor, bval]
  | cons a e ih =>
    intro S hS
    cases S with
    | nil => simp at hS
    | cons s S =>
      simp only [andL, pSor, List.zipWith_cons_cons, bval] at ih ⊢
      rw [ih S (by simpa using hS), any_eq]
      rcases Nat.eq_zero_or_pos (bval e) with h0 | h0
      · rw [h0]; simp only [zero_add, Nat.clog_one_right, pow_zero, Nat.mod_one, mul_zero, add_zero,
          ne_eq, not_true_eq_false, decide_false, Bool.or_false, mul_zero]
        cases a <;> cases s <;> simp [show Nat.clog 2 2 = 1 by decide] <;> omega
      · rw [clog_step _ _ (by cases a <;> simp) h0, mod_two_mul _ _ _ (by cases s <;> simp)]
        have : decide (bval e ≠ 0) = true := by simp; omega
        rw [this]; cases a <;> cases s <;> simp

lemma pLt_eq : ∀ (a b : List Bool) (acc : Bool), a.length = b.length →
    pLt acc a b = decide (bval a < bval b ∨ (bval a = bval b ∧ acc = true)) := by
  intro a
  induction a with
  | nil => intro b acc h; cases b <;> simp_all [pLt, bval]
  | cons x a ih =>
    intro b acc h
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [pLt, bval]
      rw [ih b _ (by simpa using h)]
      rw [Bool.eq_iff_iff]; cases x <;> cases y <;> cases acc <;> simp <;> omega

lemma pInc_length : ∀ (a : List Bool) (c : Bool), (pInc c a).length = a.length := by
  intro a; induction a with
  | nil => intro c; rfl
  | cons x a ih => intro c; simp [pInc, ih]

lemma pInc_eq : ∀ (a : List Bool) (c : Bool), bval a + c.toNat < 2 ^ a.length →
    bval (pInc c a) = bval a + c.toNat := by
  intro a; induction a with
  | nil => intro c h; cases c <;> simp_all [bval, pInc]
  | cons x a ih =>
    intro c h
    simp only [pInc, bval, List.length_cons, pow_succ] at h ⊢
    have hl := bval_lt a
    rw [ih]
    · cases x <;> cases c <;> simp <;> omega
    · cases x <;> cases c <;> simp at h ⊢ <;> omega

lemma enc_eq_of_bval {l : List Bool} {W n : ℕ} (hl : l.length = W) (hv : bval l = n) : l = enc W n :=
  eq_enc_of hl hv

lemma bval_enc_of_lt {W n : ℕ} (h : n < 2 ^ W) : bval (enc W n) = n := by
  rw [bval_enc, Nat.mod_eq_of_lt h]

def pslot (Kb two S c : List Bool) (ok alive : Bool) (res : List Bool) :
    List Bool × Bool × Bool × List Bool :=
  let z := !(c.any id)
  let e := muxL z two c
  let v := andL S (pSor e)
  let a := pLt false c Kb && !(pLt false e v)
  let e0 := a && z
  let e1 := (a && !z) && alive
  let one := v.headD false && !(v.tail.any id)
  (pInc a c,
   if e0 then !(v.getD 1 false) else (if e1 then (ok || one) else ok),
   if e0 then v.getD 1 false else (if e1 then !(v.any id) else alive),
   muxL e0 v (muxL (e1 && one) (pInc true c) res))

lemma enc_one (W n : ℕ) (hW : 2 ≤ W) (h : n < 2 ^ W) :
    ((enc W n).headD false && !((enc W n).tail.any id)) = decide (n = 1) := by
  obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
  have h2 : n / 2 < 2 ^ W' := by
    rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at h; exact h
  simp only [enc, List.headD_cons, List.tail_cons]
  rw [any_eq, bval_enc_of_lt h2, Bool.eq_iff_iff]; simp; omega

lemma enc_get1 (W n : ℕ) (hW : 2 ≤ W) : (enc W n).getD 1 false = decide (n / 2 % 2 = 1) := by
  obtain ⟨W', rfl⟩ : ∃ W', W = W' + 2 := ⟨W - 2, by omega⟩
  rfl

lemma ite_enc (W a b : ℕ) (t : Bool) : (if t then enc W a else enc W b) = enc W (if t then a else b) := by
  cases t <;> rfl

lemma muxL_enc (W a b : ℕ) (s : Bool) : muxL s (enc W a) (enc W b) = if s then enc W a else enc W b :=
  muxL_eq _ _ _ (by simp [enc_length])

lemma eV_le (c K : ℕ) (hc : c < K) : eV c ≤ K + 2 := by unfold eV; split_ifs <;> omega

theorem pslot_ok (K W c res : ℕ) (ok alive : Bool) (S : List Bool) (hS : S.length = W)
    (hW : 2 ≤ W) (hK : K + 2 < 2 ^ W) (hc : c ≤ K) (hres : res < 2 ^ W) :
    pslot (enc W K) (enc W 2) S (enc W c) ok alive (enc W res) =
      (enc W (step K (c, ⟨ok, alive, res⟩) (bval S)).1,
       (step K (c, ⟨ok, alive, res⟩) (bval S)).2.ok,
       (step K (c, ⟨ok, alive, res⟩) (bval S)).2.alive,
       enc W (step K (c, ⟨ok, alive, res⟩) (bval S)).2.res) := by
  have hcW : c < 2 ^ W := by omega
  have hKW : K < 2 ^ W := by omega
  have hz : (enc W c).any id = decide (c ≠ 0) := by rw [any_eq, bval_enc_of_lt hcW]
  have heV : eV c < 2 ^ W := by unfold eV; split_ifs <;> omega
  have he : muxL (!decide (c ≠ 0)) (enc W 2) (enc W c) = enc W (eV c) := by
    rw [muxL_eq _ _ _ (by simp [enc_length])]; unfold eV; by_cases h : c = 0 <;> simp [h]
  set vn := bval S % 2 ^ bW c with hvn
  have hbW : bW c ≤ W := by
    unfold bW; rw [Nat.clog_le_iff_le_pow (by norm_num)]
    calc eV c + 1 ≤ 2 ^ W := heV
      _ = 2 ^ W := rfl
  have hvnlt : vn < 2 ^ W := lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by norm_num) hbW)
  have hv : andL S (pSor (enc W (eV c))) = enc W vn := by
    apply enc_eq_of_bval
    · simp [andL_length, pSor_length, enc_length, hS]
    · rw [mask_eq _ _ (by simp [hS, enc_length]), bval_enc_of_lt heV]; rfl
  have hgt : pLt false (enc W (eV c)) (enc W vn) = decide (eV c < vn) := by
    rw [pLt_eq _ _ _ (by simp [enc_length]), bval_enc_of_lt heV, bval_enc_of_lt hvnlt]; simp
  have hact : pLt false (enc W c) (enc W K) = decide (c < K) := by
    rw [pLt_eq _ _ _ (by simp [enc_length]), bval_enc_of_lt hcW, bval_enc_of_lt hKW]; simp
  simp only [pslot]
  rw [hz, he, hv, hgt, hact, enc_one W vn hW hvnlt, enc_get1 W vn hW, any_eq, bval_enc_of_lt hvnlt]
  have hinc : ∀ b : Bool, c + b.toNat ≤ K → pInc b (enc W c) = enc W (c + b.toNat) := by
    intro b hb
    apply enc_eq_of_bval
    · simp [pInc_length, enc_length]
    · rw [pInc_eq _ _ (by rw [enc_length, bval_enc_of_lt hcW]; omega), bval_enc_of_lt hcW]
  by_cases hacc : c < K ∧ vn ≤ eV c
  · have hstep : step K (c, ⟨ok, alive, res⟩) (bval S) = (c+1, upd c vn ⟨ok, alive, res⟩) := by
      simp only [step]; rw [if_pos hacc]
    rw [hstep]
    have ha : (decide (c < K) && !decide (eV c < vn)) = true := by simp; omega
    rw [ha, hinc true (by simp; omega)]
    simp only [muxL_enc, Bool.toNat_true]
    by_cases hc0 : c = 0
    · subst hc0
      have hv2 : vn ≤ 2 := by simpa [eV] using hacc.2
      rcases (by omega : vn = 0 ∨ vn = 1 ∨ vn = 2) with h | h | h <;> simp [h, upd, muxL_enc, ite_enc]
    · cases alive <;> rcases (by omega : vn = 0 ∨ vn = 1 ∨ 2 ≤ vn) with h | h | h
      · simp [h, upd, hc0, muxL_enc, ite_enc]
      · simp [h, upd, hc0, muxL_enc, ite_enc]
      · simp [upd, hc0, muxL_enc, ite_enc, show vn ≠ 0 by omega, show vn ≠ 1 by omega]
      · simp [h, upd, hc0, muxL_enc, ite_enc]
      · simp [h, upd, hc0, muxL_enc, ite_enc]
      · simp [upd, hc0, muxL_enc, ite_enc, show vn ≠ 0 by omega, show vn ≠ 1 by omega]
  · have hstep : step K (c, ⟨ok, alive, res⟩) (bval S) = (c, ⟨ok, alive, res⟩) := by
      simp only [step]; rw [if_neg hacc]
    rw [hstep]
    have ha : (decide (c < K) && !decide (eV c < vn)) = false := by simp; omega
    rw [ha, hinc false (by simp; omega)]
    have hl : (pInc true (enc W c)).length = (enc W res).length := by simp [pInc_length, enc_length]
    simp [muxL_eq _ _ _ hl, muxL_enc]

end L19


namespace L19
open WitnessIsolation.AffineCollapse

section
variable (r : ℕ)

def stageA (gs : List Gate) (Kw two Sw cw : List ℕ) : List Gate × (ℕ × List ℕ × ℕ × List ℕ) :=
  let q0 := gConst r gs false
  let q1 := cAny r q0.1 cw
  let q2 := gNot r q1.1 q1.2
  let q3 := cMap2 (fun g a b => gMux r g q2.2 a b) q2.1 two cw
  let q4 := cSor r q3.1 q3.2
  let q5 := cMap2 (gAnd r) q4.1 Sw q4.2
  let q6 := cLt r q5.1 q0.2 cw Kw
  let q7 := cLt r q6.1 q0.2 q3.2 q5.2
  let q8 := gNot r q7.1 q7.2
  let q9 := gAnd r q8.1 q6.2 q8.2
  let q10 := cInc r q9.1 q9.2 cw
  (q10.1, (q2.2, q5.2, q9.2, q10.2))
end

variable {r : ℕ}

lemma mux_op (s m : ℕ) (hs : ∀ gs : List Gate, m ≤ gs.length → OkW r gs s) :
    ∀ gs : List Gate, m ≤ gs.length → ∀ a b, OkW r gs a → OkW r gs b →
      S1 r gs ((fun g a b => gMux r g s a b) gs a b) 4 (fun ρ => (fun ρ p q => if ρ s then p else q) ρ (ρ a) (ρ b)) :=
  fun gs hm a b ha hb => gMux_spec (hs gs hm) ha hb

lemma and_op : ∀ gs : List Gate, 0 ≤ gs.length → ∀ a b, OkW r gs a → OkW r gs b →
      S1 r gs (gAnd r gs a b) 1 (fun ρ => (fun _ p q => p && q) ρ (ρ a) (ρ b)) :=
  fun _ _ _ _ ha hb => gAnd_spec ha hb

theorem stageA_spec (gs : List Gate) (W : ℕ) (Kw two Sw cw : List ℕ)
    (hK : OkL r gs Kw) (h2 : OkL r gs two) (hS : OkL r gs Sw) (hc : OkL r gs cw)
    (lK : Kw.length = W) (l2 : two.length = W) (lS : Sw.length = W) (lc : cw.length = W) :
    Ext r gs (stageA r gs Kw two Sw cw).1 ∧ OkW r (stageA r gs Kw two Sw cw).1 (stageA r gs Kw two Sw cw).2.1 ∧
    OkL r (stageA r gs Kw two Sw cw).1 (stageA r gs Kw two Sw cw).2.2.1 ∧
    OkW r (stageA r gs Kw two Sw cw).1 (stageA r gs Kw two Sw cw).2.2.2.1 ∧
    OkL r (stageA r gs Kw two Sw cw).1 (stageA r gs Kw two Sw cw).2.2.2.2 ∧
    (stageA r gs Kw two Sw cw).2.2.1.length = W ∧ (stageA r gs Kw two Sw cw).2.2.2.2.length = W ∧
    (stageA r gs Kw two Sw cw).1.length ≤ gs.length + (30 * W + 6) ∧
    ∀ G, Ext r (stageA r gs Kw two Sw cw).1 G → ∀ x : Bits r,
      rd x G (stageA r gs Kw two Sw cw).2.1 = !((cw.map (rd x G)).any id) ∧
      (stageA r gs Kw two Sw cw).2.2.1.map (rd x G) = andL (Sw.map (rd x G))
        (pSor (muxL (rd x G (stageA r gs Kw two Sw cw).2.1) (two.map (rd x G)) (cw.map (rd x G)))) ∧
      rd x G (stageA r gs Kw two Sw cw).2.2.2.1 = (pLt false (cw.map (rd x G)) (Kw.map (rd x G)) &&
        !(pLt false (muxL (rd x G (stageA r gs Kw two Sw cw).2.1) (two.map (rd x G)) (cw.map (rd x G)))
          ((stageA r gs Kw two Sw cw).2.2.1.map (rd x G)))) ∧
      (stageA r gs Kw two Sw cw).2.2.2.2.map (rd x G) =
        pInc (rd x G (stageA r gs Kw two Sw cw).2.2.2.1) (cw.map (rd x G)) := by
  simp only [stageA]
  set q0 := gConst r gs false with hq0
  set q1 := cAny r q0.1 cw with hq1
  set q2 := gNot r q1.1 q1.2 with hq2
  set q3 := cMap2 (fun g a b => gMux r g q2.2 a b) q2.1 two cw with hq3
  set q4 := cSor r q3.1 q3.2 with hq4
  set q5 := cMap2 (gAnd r) q4.1 Sw q4.2 with hq5
  set q6 := cLt r q5.1 q0.2 cw Kw with hq6
  set q7 := cLt r q6.1 q0.2 q3.2 q5.2 with hq7
  set q8 := gNot r q7.1 q7.2 with hq8
  set q9 := gAnd r q8.1 q6.2 q8.2 with hq9
  set q10 := cInc r q9.1 q9.2 cw with hq10
  obtain ⟨e0, o0, k0, s0⟩ : S1 r gs q0 1 (fun _ => false) := gConst_spec gs false
  have l0 := e0.len
  obtain ⟨e1, o1, k1, s1⟩ : S1 r q0.1 q1 (cw.length + 1) (fun ρ => (cw.map ρ).any id) :=
    cAny_spec _ cw (OkL.le l0 hc)
  have l1 := e1.len
  obtain ⟨e2, o2, k2, s2⟩ : S1 r q1.1 q2 1 (fun ρ => !ρ q1.2) := gNot_spec o1
  have l2' := e2.len
  obtain ⟨e3, o3, k3, s3⟩ : SL r q2.1 q3 (4 * two.length)
      (fun ρ => List.zipWith ((fun ρ p q => if ρ q2.2 then p else q) ρ) (two.map ρ) (cw.map ρ)) :=
    cMap2_spec (r := r) _ 4 _ _ (mux_op _ _ (fun g hg => o2.le hg)) two cw _ le_rfl
      (OkL.le (by omega) h2) (OkL.le (by omega) hc) (by omega)
  have l3 := e3.len
  have len3 : q3.2.length = W := by rw [hq3, cMap2_length]; omega
  obtain ⟨⟨e4, o4, k4, s4⟩, len4⟩ : SL r q3.1 q4 q3.2.length (fun ρ => pSor (q3.2.map ρ)) ∧
      q4.2.length = q3.2.length := cSor_spec _ _ (OkL.le le_rfl o3)
  have l4 := e4.len
  obtain ⟨e5, o5, k5, s5⟩ : SL r q4.1 q5 (1 * Sw.length)
      (fun ρ => List.zipWith ((fun _ p q => p && q) ρ) (Sw.map ρ) (q4.2.map ρ)) :=
    cMap2_spec (r := r) _ 1 0 _ and_op Sw _ _ (Nat.zero_le _) (OkL.le (by omega) hS)
      (OkL.le le_rfl o4) (by omega)
  have l5 := e5.len
  have len5 : q5.2.length = W := by rw [hq5, cMap2_length]; omega
  obtain ⟨e6, o6, k6, s6⟩ : S1 r q5.1 q6 (9 * cw.length)
      (fun ρ => pLt (ρ q0.2) (cw.map ρ) (Kw.map ρ)) :=
    cLt_spec cw Kw _ _ (o0.le (by omega)) (OkL.le (by omega) hc) (OkL.le (by omega) hK)
  have l6 := e6.len
  obtain ⟨e7, o7, k7, s7⟩ : S1 r q6.1 q7 (9 * q3.2.length)
      (fun ρ => pLt (ρ q0.2) (q3.2.map ρ) (q5.2.map ρ)) :=
    cLt_spec _ _ _ _ (o0.le (by omega)) (OkL.le (by omega) o3) (OkL.le l6 o5)
  have l7 := e7.len
  obtain ⟨e8, o8, k8, s8⟩ : S1 r q7.1 q8 1 (fun ρ => !ρ q7.2) := gNot_spec o7
  have l8 := e8.len
  obtain ⟨e9, o9, k9, s9⟩ : S1 r q8.1 q9 1 (fun ρ => ρ q6.2 && ρ q8.2) :=
    gAnd_spec (o6.le (by omega)) o8
  have l9 := e9.len
  obtain ⟨e10, o10, k10, s10⟩ : SL r q9.1 q10 (5 * cw.length) (fun ρ => pInc (ρ q9.2) (cw.map ρ)) :=
    cInc_spec cw _ _ o9 (OkL.le (by omega) hc)
  have l10 := e10.len
  refine ⟨e0.trans r (e1.trans r (e2.trans r (e3.trans r (e4.trans r (e5.trans r (e6.trans r
    (e7.trans r (e8.trans r (e9.trans r e10))))))))), o2.le (by omega), OkL.le (by omega) o5,
    o9.le (by omega), OkL.le le_rfl o10, len5, by rw [hq10, cInc_length]; exact lc, ?_, ?_⟩
  · rw [lc] at k1 k6 k10; rw [l2] at k3; rw [lS] at k5; rw [len3] at k7; rw [len3] at k4
    omega
  · intro G hG x
    have h9 := e10.trans r hG; have h8 := e9.trans r h9; have h7 := e8.trans r h8
    have h6 := e7.trans r h7; have h5 := e6.trans r h6; have h4 := e5.trans r h5
    have h3 := e4.trans r h4; have h2 := e3.trans r h3; have h1 := e2.trans r h2
    have h0 := e1.trans r h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [s2 G h2 x, s1 G h1 x]
    · simp only [s5 G h5 x, s4 G h4 x, s3 G h3 x]; rfl
    · simp only [s9 G h9 x, s8 G h8 x, s7 G h7 x, s6 G h6 x, s0 G h0 x, s3 G h3 x]; rfl
    · simp only [s10 G hG x]

end L19


namespace L19
open WitnessIsolation.AffineCollapse

section
variable (r : ℕ)

def stageB (gs : List Gate) (z a : ℕ) (v : List ℕ) (ok al : ℕ) : List Gate × (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  let b1 := gAnd r gs a z
  let b2 := gNot r b1.1 z
  let b3 := gAnd r b2.1 a b2.2
  let b4 := gAnd r b3.1 b3.2 al
  let b5 := cAny r b4.1 v.tail
  let b6 := gNot r b5.1 b5.2
  let b7 := gAnd r b6.1 (v.headD 0) b6.2
  let b8 := cAny r b7.1 v
  let b9 := gNot r b8.1 b8.2
  let b10 := gMux r b9.1 b4.2 b9.2 al
  let b11 := gMux r b10.1 b1.2 (v.getD 1 0) b10.2
  let b12 := gOr r b11.1 ok b7.2
  let b13 := gMux r b12.1 b4.2 b12.2 ok
  let b14 := gNot r b13.1 (v.getD 1 0)
  let b15 := gMux r b14.1 b1.2 b14.2 b13.2
  (b15.1, (b1.2, b4.2, b7.2, b15.2, b11.2))

def stageC (gs : List Gate) (cw resw : List ℕ) (e0 e1 one : ℕ) (v : List ℕ) : List Gate × List ℕ :=
  let c0 := gConst r gs true
  let c1 := cInc r c0.1 c0.2 cw
  let c2 := gAnd r c1.1 e1 one
  let c3 := cMap2 (fun g a b => gMux r g c2.2 a b) c2.1 c1.2 resw
  let c4 := cMap2 (fun g a b => gMux r g e0 a b) c3.1 v c3.2
  (c4.1, c4.2)
end

variable {r : ℕ}

theorem stageB_spec (gs : List Gate) (W : ℕ) (z a : ℕ) (v : List ℕ) (ok al : ℕ)
    (hz : OkW r gs z) (ha : OkW r gs a) (hv : OkL r gs v) (hok : OkW r gs ok) (hal : OkW r gs al)
    (lv : v.length = W) (hW : 2 ≤ W) :
    Ext r gs (stageB r gs z a v ok al).1 ∧
    OkW r (stageB r gs z a v ok al).1 (stageB r gs z a v ok al).2.1 ∧
    OkW r (stageB r gs z a v ok al).1 (stageB r gs z a v ok al).2.2.1 ∧
    OkW r (stageB r gs z a v ok al).1 (stageB r gs z a v ok al).2.2.2.1 ∧
    OkW r (stageB r gs z a v ok al).1 (stageB r gs z a v ok al).2.2.2.2.1 ∧
    OkW r (stageB r gs z a v ok al).1 (stageB r gs z a v ok al).2.2.2.2.2 ∧
    (stageB r gs z a v ok al).1.length ≤ gs.length + (2 * W + 30) ∧
    ∀ G, Ext r (stageB r gs z a v ok al).1 G → ∀ x : Bits r,
      let ρ := rd x G
      ρ (stageB r gs z a v ok al).2.1 = (ρ a && ρ z) ∧
      ρ (stageB r gs z a v ok al).2.2.1 = ((ρ a && !ρ z) && ρ al) ∧
      ρ (stageB r gs z a v ok al).2.2.2.1 = ((v.map ρ).headD false && !((v.map ρ).tail.any id)) ∧
      ρ (stageB r gs z a v ok al).2.2.2.2.1 =
        (if (ρ a && ρ z) then !((v.map ρ).getD 1 false) else
          (if ((ρ a && !ρ z) && ρ al) then (ρ ok || ((v.map ρ).headD false && !((v.map ρ).tail.any id)))
            else ρ ok)) ∧
      ρ (stageB r gs z a v ok al).2.2.2.2.2 =
        (if (ρ a && ρ z) then (v.map ρ).getD 1 false else
          (if ((ρ a && !ρ z) && ρ al) then !((v.map ρ).any id) else ρ al)) := by
  obtain ⟨v0, v1, vr, rfl⟩ : ∃ v0 v1 vr, v = v0 :: v1 :: vr := by
    match v, lv with
    | v0 :: v1 :: vr, _ => exact ⟨v0, v1, vr, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
  have hv0 : OkW r gs v0 := hv v0 (by simp)
  have hv1 : OkW r gs v1 := hv v1 (by simp)
  have hvr : OkL r gs (v1 :: vr) := fun w hw => hv w (by simp at hw ⊢; tauto)
  simp only [stageB, List.tail_cons, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  set b1 := gAnd r gs a z with hb1
  set b2 := gNot r b1.1 z with hb2
  set b3 := gAnd r b2.1 a b2.2 with hb3
  set b4 := gAnd r b3.1 b3.2 al with hb4
  set b5 := cAny r b4.1 (v1 :: vr) with hb5
  set b6 := gNot r b5.1 b5.2 with hb6
  set b7 := gAnd r b6.1 v0 b6.2 with hb7
  set b8 := cAny r b7.1 (v0 :: v1 :: vr) with hb8
  set b9 := gNot r b8.1 b8.2 with hb9
  set b10 := gMux r b9.1 b4.2 b9.2 al with hb10
  set b11 := gMux r b10.1 b1.2 v1 b10.2 with hb11
  set b12 := gOr r b11.1 ok b7.2 with hb12
  set b13 := gMux r b12.1 b4.2 b12.2 ok with hb13
  set b14 := gNot r b13.1 v1 with hb14
  set b15 := gMux r b14.1 b1.2 b14.2 b13.2 with hb15
  obtain ⟨e1, o1, k1, s1⟩ : S1 r gs b1 1 (fun ρ => ρ a && ρ z) := gAnd_spec ha hz
  have l1 := e1.len
  obtain ⟨e2, o2, k2, s2⟩ : S1 r b1.1 b2 1 (fun ρ => !ρ z) := gNot_spec (hz.le l1)
  have l2 := e2.len
  obtain ⟨e3, o3, k3, s3⟩ : S1 r b2.1 b3 1 (fun ρ => ρ a && ρ b2.2) := gAnd_spec (ha.le (by omega)) o2
  have l3 := e3.len
  obtain ⟨e4, o4, k4, s4⟩ : S1 r b3.1 b4 1 (fun ρ => ρ b3.2 && ρ al) := gAnd_spec o3 (hal.le (by omega))
  have l4 := e4.len
  obtain ⟨e5, o5, k5, s5⟩ : S1 r b4.1 b5 ((v1 :: vr).length + 1) (fun ρ => ((v1 :: vr).map ρ).any id) :=
    cAny_spec _ _ (OkL.le (by omega) hvr)
  have l5 := e5.len
  obtain ⟨e6, o6, k6, s6⟩ : S1 r b5.1 b6 1 (fun ρ => !ρ b5.2) := gNot_spec o5
  have l6 := e6.len
  obtain ⟨e7, o7, k7, s7⟩ : S1 r b6.1 b7 1 (fun ρ => ρ v0 && ρ b6.2) := gAnd_spec (hv0.le (by omega)) o6
  have l7 := e7.len
  obtain ⟨e8, o8, k8, s8⟩ : S1 r b7.1 b8 ((v0 :: v1 :: vr).length + 1)
      (fun ρ => ((v0 :: v1 :: vr).map ρ).any id) := cAny_spec _ _ (OkL.le (by omega) hv)
  have l8 := e8.len
  obtain ⟨e9, o9, k9, s9⟩ : S1 r b8.1 b9 1 (fun ρ => !ρ b8.2) := gNot_spec o8
  have l9 := e9.len
  obtain ⟨e10, o10, k10, s10⟩ : S1 r b9.1 b10 4 (fun ρ => if ρ b4.2 then ρ b9.2 else ρ al) :=
    gMux_spec (o4.le (by omega)) o9 (hal.le (by omega))
  have l10 := e10.len
  obtain ⟨e11, o11, k11, s11⟩ : S1 r b10.1 b11 4 (fun ρ => if ρ b1.2 then ρ v1 else ρ b10.2) :=
    gMux_spec (o1.le (by omega)) (hv1.le (by omega)) o10
  have l11 := e11.len
  obtain ⟨e12, o12, k12, s12⟩ : S1 r b11.1 b12 1 (fun ρ => ρ ok || ρ b7.2) :=
    gOr_spec (hok.le (by omega)) (o7.le (by omega))
  have l12 := e12.len
  obtain ⟨e13, o13, k13, s13⟩ : S1 r b12.1 b13 4 (fun ρ => if ρ b4.2 then ρ b12.2 else ρ ok) :=
    gMux_spec (o4.le (by omega)) o12 (hok.le (by omega))
  have l13 := e13.len
  obtain ⟨e14, o14, k14, s14⟩ : S1 r b13.1 b14 1 (fun ρ => !ρ v1) := gNot_spec (hv1.le (by omega))
  have l14 := e14.len
  obtain ⟨e15, o15, k15, s15⟩ : S1 r b14.1 b15 4 (fun ρ => if ρ b1.2 then ρ b14.2 else ρ b13.2) :=
    gMux_spec (o1.le (by omega)) o14 (o13.le (by omega))
  have l15 := e15.len
  have eAll : Ext r gs b15.1 := e1.trans r (e2.trans r (e3.trans r (e4.trans r (e5.trans r (e6.trans r
    (e7.trans r (e8.trans r (e9.trans r (e10.trans r (e11.trans r (e12.trans r (e13.trans r
    (e14.trans r e15)))))))))))))
  refine ⟨eAll, o1.le (by omega), o4.le (by omega), o7.le (by omega), o15, o11.le (by omega), ?_, ?_⟩
  · simp only [List.length_cons] at k5 k8 lv; omega
  · intro G hG x
    have h14 := e15.trans r hG; have h13 := e14.trans r h14; have h12 := e13.trans r h13
    have h11 := e12.trans r h12; have h10 := e11.trans r h11; have h9 := e10.trans r h10
    have h8 := e9.trans r h9; have h7 := e8.trans r h8; have h6 := e7.trans r h7
    have h5 := e6.trans r h6; have h4 := e5.trans r h5; have h3 := e4.trans r h4
    have h2 := e3.trans r h3; have h1 := e2.trans r h2
    simp only [List.map_cons, List.headD_cons, List.tail_cons, List.getD_cons_succ, List.getD_cons_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [s1 G h1 x]
    · simp only [s4 G h4 x, s3 G h3 x, s2 G h2 x]
    · simp only [s7 G h7 x, s6 G h6 x, s5 G h5 x, List.map_cons]
    · simp only [s15 G hG x, s14 G h14 x, s13 G h13 x, s12 G h12 x, s7 G h7 x, s6 G h6 x, s5 G h5 x,
        s4 G h4 x, s3 G h3 x, s2 G h2 x, s1 G h1 x, List.map_cons]
    · simp only [s11 G h11 x, s10 G h10 x, s9 G h9 x, s8 G h8 x, s4 G h4 x, s3 G h3 x, s2 G h2 x,
        s1 G h1 x, List.map_cons]

end L19


namespace L19
open WitnessIsolation.AffineCollapse

variable {r : ℕ}

theorem stageC_spec (gs : List Gate) (W : ℕ) (cw resw : List ℕ) (e0 e1 one : ℕ) (v : List ℕ)
    (hc : OkL r gs cw) (hres : OkL r gs resw) (h0 : OkW r gs e0) (h1 : OkW r gs e1)
    (hone : OkW r gs one) (hv : OkL r gs v)
    (lc : cw.length = W) (lr : resw.length = W) (lv : v.length = W) :
    Ext r gs (stageC r gs cw resw e0 e1 one v).1 ∧
    OkL r (stageC r gs cw resw e0 e1 one v).1 (stageC r gs cw resw e0 e1 one v).2 ∧
    (stageC r gs cw resw e0 e1 one v).2.length = W ∧
    (stageC r gs cw resw e0 e1 one v).1.length ≤ gs.length + (13 * W + 2) ∧
    ∀ G, Ext r (stageC r gs cw resw e0 e1 one v).1 G → ∀ x : Bits r,
      (stageC r gs cw resw e0 e1 one v).2.map (rd x G) =
        muxL (rd x G e0) (v.map (rd x G))
          (muxL (rd x G e1 && rd x G one) (pInc true (cw.map (rd x G))) (resw.map (rd x G))) := by
  simp only [stageC]
  set c0 := gConst r gs true with hc0
  set c1 := cInc r c0.1 c0.2 cw with hc1
  set c2 := gAnd r c1.1 e1 one with hc2
  set c3 := cMap2 (fun g a b => gMux r g c2.2 a b) c2.1 c1.2 resw with hc3
  set c4 := cMap2 (fun g a b => gMux r g e0 a b) c3.1 v c3.2 with hc4
  obtain ⟨f0, o0, k0, s0⟩ : S1 r gs c0 1 (fun _ => true) := gConst_spec gs true
  have l0 := f0.len
  obtain ⟨f1, o1, k1, s1⟩ : SL r c0.1 c1 (5 * cw.length) (fun ρ => pInc (ρ c0.2) (cw.map ρ)) :=
    cInc_spec cw _ _ o0 (OkL.le l0 hc)
  have l1 := f1.len
  have len1 : c1.2.length = W := by rw [hc1, cInc_length]; exact lc
  obtain ⟨f2, o2, k2, s2⟩ : S1 r c1.1 c2 1 (fun ρ => ρ e1 && ρ one) :=
    gAnd_spec (h1.le (by omega)) (hone.le (by omega))
  have l2 := f2.len
  obtain ⟨f3, o3, k3, s3⟩ : SL r c2.1 c3 (4 * c1.2.length)
      (fun ρ => List.zipWith ((fun ρ p q => if ρ c2.2 then p else q) ρ) (c1.2.map ρ) (resw.map ρ)) :=
    cMap2_spec (r := r) _ 4 _ _ (mux_op _ _ (fun g hg => o2.le hg)) _ _ _ le_rfl
      (OkL.le l2 o1) (OkL.le (by omega) hres) (by omega)
  have l3 := f3.len
  have len3 : c3.2.length = W := by rw [hc3, cMap2_length]; omega
  obtain ⟨f4, o4, k4, s4⟩ : SL r c3.1 c4 (4 * v.length)
      (fun ρ => List.zipWith ((fun ρ p q => if ρ e0 then p else q) ρ) (v.map ρ) (c3.2.map ρ)) :=
    cMap2_spec (r := r) _ 4 gs.length _ (mux_op _ _ (fun g hg => h0.le hg)) _ _ _ (by omega)
      (OkL.le (by omega) hv) (OkL.le le_rfl o3) (by omega)
  have l4 := f4.len
  have len4 : c4.2.length = W := by rw [hc4, cMap2_length]; omega
  refine ⟨f0.trans r (f1.trans r (f2.trans r (f3.trans r f4))), OkL.le le_rfl o4, len4, ?_, ?_⟩
  · rw [lc] at k1; rw [len1] at k3; rw [lv] at k4; omega
  · intro G hG x
    have h3 := f4.trans r hG; have h2 := f3.trans r h3; have h1' := f2.trans r h2
    have h0' := f1.trans r h1'
    simp only [s4 G hG x, s3 G h3 x, s2 G h2 x, s1 G h1' x, s0 G h0' x]
    rfl

section
variable (r)
def cslot (gs : List Gate) (Kw two Sw cw : List ℕ) (ok al : ℕ) (resw : List ℕ) :
    List Gate × (List ℕ × ℕ × ℕ × List ℕ) :=
  let A := stageA r gs Kw two Sw cw
  let B := stageB r A.1 A.2.1 A.2.2.2.1 A.2.2.1 ok al
  let C := stageC r B.1 cw resw B.2.1 B.2.2.1 B.2.2.2.1 A.2.2.1
  (C.1, (A.2.2.2.2, B.2.2.2.2.1, B.2.2.2.2.2, C.2))
end

theorem cslot_spec (gs : List Gate) (W : ℕ) (Kw two Sw cw : List ℕ) (ok al : ℕ) (resw : List ℕ)
    (hK : OkL r gs Kw) (h2 : OkL r gs two) (hS : OkL r gs Sw) (hc : OkL r gs cw)
    (hok : OkW r gs ok) (hal : OkW r gs al) (hres : OkL r gs resw)
    (lK : Kw.length = W) (l2 : two.length = W) (lS : Sw.length = W) (lc : cw.length = W)
    (lr : resw.length = W) (hW : 2 ≤ W) :
    let p := cslot r gs Kw two Sw cw ok al resw
    Ext r gs p.1 ∧ OkL r p.1 p.2.1 ∧ OkW r p.1 p.2.2.1 ∧ OkW r p.1 p.2.2.2.1 ∧ OkL r p.1 p.2.2.2.2 ∧
    p.2.1.length = W ∧ p.2.2.2.2.length = W ∧
    p.1.length ≤ gs.length + (50 * W + 40) ∧
    ∀ G, Ext r p.1 G → ∀ x : Bits r,
      (p.2.1.map (rd x G), rd x G p.2.2.1, rd x G p.2.2.2.1, p.2.2.2.2.map (rd x G)) =
        pslot (Kw.map (rd x G)) (two.map (rd x G)) (Sw.map (rd x G)) (cw.map (rd x G))
          (rd x G ok) (rd x G al) (resw.map (rd x G)) := by
  intro p
  simp only [p, cslot]
  obtain ⟨eA, zA, vA, aA, cA, lvA, lcA, kA, sA⟩ := stageA_spec gs W Kw two Sw cw hK h2 hS hc lK l2 lS lc
  set A := stageA r gs Kw two Sw cw with hA
  have lA := eA.len
  obtain ⟨eB, o1B, o2B, o3B, o4B, o5B, kB, sB⟩ := stageB_spec A.1 W A.2.1 A.2.2.2.1 A.2.2.1 ok al
    zA aA vA (hok.le lA) (hal.le lA) lvA hW
  set B := stageB r A.1 A.2.1 A.2.2.2.1 A.2.2.1 ok al with hB
  have lB := eB.len
  obtain ⟨eC, oC, lC, kC, sC⟩ := stageC_spec B.1 W cw resw B.2.1 B.2.2.1 B.2.2.2.1 A.2.2.1
    (OkL.le (by omega) hc) (OkL.le (by omega) hres) o1B o2B o3B (OkL.le lB vA) lc lr lvA
  set C := stageC r B.1 cw resw B.2.1 B.2.2.1 B.2.2.2.1 A.2.2.1 with hC
  have lC' := eC.len
  refine ⟨eA.trans r (eB.trans r eC), OkL.le (by omega) cA, o4B.le lC', o5B.le lC', oC, lcA, lC,
    by omega, ?_⟩
  intro G hG x
  have hGB := eC.trans r hG
  have hGA := eB.trans r hGB
  obtain ⟨sA1, sA2, sA3, sA4⟩ := sA G hGA x
  obtain ⟨sB1, sB2, sB3, sB4, sB5⟩ := sB G hGB x
  have sC1 := sC G hG x
  simp only [pslot]
  rw [sA4, sC1, sB4, sB5, sB1, sB2, sB3, sA3, sA2, sA1]

end L19


namespace L19
open WitnessIsolation.AffineCollapse

/-! Invariant of the abstract process -/

def Inv (K : ℕ) (cs : ℕ × St) : Prop := cs.1 ≤ K ∧ cs.2.res ≤ K + 2 ∧ (cs.2.ok = true → cs.2.res ≤ cs.1)

lemma Inv_step (K : ℕ) (cs : ℕ × St) (S : ℕ) (h : Inv K cs) : Inv K (step K cs S) := by
  obtain ⟨c, ok, al, res⟩ := cs
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  unfold step
  simp only
  split_ifs with hc
  · set v := S % 2 ^ bW c
    have hv := hc.2
    refine ⟨by omega, ?_, ?_⟩
    · simp only [upd]
      by_cases h0 : c = 0
      · simp only [h0, if_true]; simp [eV, h0] at hv; omega
      · simp only [h0, if_false]
        cases al <;> simp
        · omega
        · split_ifs <;> simp <;> omega
    · simp only [upd]
      by_cases h0 : c = 0
      · simp only [h0, if_true]; simp [eV, h0] at hv; simp <;> omega
      · simp only [h0, if_false]
        cases al <;> simp
        · intro h; have := h3 h; omega
        · split_ifs <;> simp <;> (try intro h) <;> (try have := h3 h) <;> omega
  · exact ⟨h1, h2, h3⟩

section Build
variable (K W M : ℕ)

def g0 : List Gate × ℕ := gConst (M * W) [] false
def g1 : List Gate × ℕ := gConst (M * W) (g0 W M).1 true
def encW (n : ℕ) : List ℕ := (enc W n).map (fun b => if b then (g1 W M).2 else (g0 W M).2)
def slotW (t : ℕ) : List ℕ := (List.range W).map (fun i => i + W * t)

def loop : ℕ → List Gate × (List ℕ × ℕ × ℕ × List ℕ)
  | 0 => ((g1 W M).1, (encW W M 0, (g0 W M).2, (g0 W M).2, encW W M 0))
  | t+1 => let p := loop t
    cslot (M * W) p.1 (encW W M K) (encW W M 2) (slotW W t) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

def rdIn {r : ℕ} (x : Bits r) (n : ℕ) : Bool := if h : n < r then x ⟨n, h⟩ else false

def slotV {r : ℕ} (x : Bits r) (t : ℕ) : List Bool := (List.range W).map (fun i => rdIn x (i + W * t))

def stS {r : ℕ} (x : Bits r) (t : ℕ) : ℕ × St :=
  ((List.range t).map (fun s => bval (slotV W x s))).foldl (step K) (0, ⟨false, false, 0⟩)
end Build

lemma stS_succ (K W : ℕ) {r : ℕ} (x : Bits r) (t : ℕ) :
    stS K W x (t+1) = step K (stS K W x t) (bval (slotV W x t)) := by
  simp [stS, List.range_succ, List.foldl_append]

lemma Inv_stS (K W : ℕ) {r : ℕ} (x : Bits r) : ∀ t, Inv K (stS K W x t) := by
  intro t; induction t with
  | zero => simp [stS, Inv]
  | succ t ih => rw [stS_succ]; exact Inv_step _ _ _ ih

lemma g0_spec (W M : ℕ) : S1 (M * W) [] (g0 W M) 1 (fun _ => false) := gConst_spec _ _
lemma g1_spec (W M : ℕ) : S1 (M * W) (g0 W M).1 (g1 W M) 1 (fun _ => true) := gConst_spec _ _

lemma g1_ext (W M : ℕ) : Ext (M * W) [] (g1 W M).1 := (g0_spec W M).1.trans _ (g1_spec W M).1

lemma g1_len (W M : ℕ) : (g1 W M).1.length = 2 := by simp [g1, g0, emit]

lemma g0_wire (W M : ℕ) : (g0 W M).2 = M * W := by simp [g0, emit]
lemma g1_wire (W M : ℕ) : (g1 W M).2 = M * W + 1 := by simp [g1, g0, emit]

lemma encW_ok (W M n : ℕ) (gs : List Gate) (h : 2 ≤ gs.length) : OkL (M * W) gs (encW W M n) := by
  intro w hw
  simp only [encW, List.mem_map] at hw
  obtain ⟨b, _, rfl⟩ := hw
  unfold OkW; cases b <;> simp [g0_wire, g1_wire] <;> omega

lemma encW_length (W M n : ℕ) : (encW W M n).length = W := by simp [encW, enc_length]

lemma encW_read (W M n : ℕ) (G : List Gate) (hG : Ext (M * W) (g1 W M).1 G) (x : Bits (M * W)) :
    (encW W M n).map (rd x G) = enc W n := by
  have hf : rd x G (g0 W M).2 = false := (g0_spec W M).2.2.2 G ((g1_spec W M).1.trans _ hG) x
  have ht : rd x G (g1 W M).2 = true := (g1_spec W M).2.2.2 G hG x
  simp only [encW, List.map_map]
  conv_rhs => rw [← List.map_id (enc W n)]
  apply List.map_congr_left; intro b _; cases b <;> simp [hf, ht]

lemma slotW_ok (W M t : ℕ) (ht : t < M) (gs : List Gate) : OkL (M * W) gs (slotW W t) := by
  intro w hw
  simp only [slotW, List.mem_map, List.mem_range] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  unfold OkW
  have : i + W * t < M * W := by
    have : W * t + W ≤ W * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
    rw [mul_comm M W]; omega
  omega

lemma slotW_read (W M t : ℕ) (ht : t < M) (G : List Gate) (x : Bits (M * W)) :
    (slotW W t).map (rd x G) = slotV W x t := by
  simp only [slotW, slotV, List.map_map]
  apply List.map_congr_left; intro i hi
  simp only [List.mem_range] at hi
  have : i + W * t < M * W := by
    have : W * t + W ≤ W * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
    rw [mul_comm M W]; omega
  simp only [Function.comp, rdIn, this, dif_pos]
  exact rd_input x G _ this

lemma slotV_length (W : ℕ) {r : ℕ} (x : Bits r) (t : ℕ) : (slotV W x t).length = W := by simp [slotV]

theorem loop_spec (K W M : ℕ) (hW : 2 ≤ W) (hK : K + 2 < 2 ^ W) : ∀ t, t ≤ M →
    let p := loop K W M t
    Ext (M * W) (g1 W M).1 p.1 ∧ OkL (M * W) p.1 p.2.1 ∧ OkW (M * W) p.1 p.2.2.1 ∧
    OkW (M * W) p.1 p.2.2.2.1 ∧ OkL (M * W) p.1 p.2.2.2.2 ∧
    p.2.1.length = W ∧ p.2.2.2.2.length = W ∧
    p.1.length ≤ 2 + t * (50 * W + 40) ∧
    ∀ G, Ext (M * W) p.1 G → ∀ x : Bits (M * W),
      (p.2.1.map (rd x G), rd x G p.2.2.1, rd x G p.2.2.2.1, p.2.2.2.2.map (rd x G)) =
        (enc W (stS K W x t).1, (stS K W x t).2.ok, (stS K W x t).2.alive, enc W (stS K W x t).2.res) := by
  intro t
  induction t with
  | zero =>
    intro _ p
    have o0 := (g0_spec W M).2.1
    have e1 := (g1_spec W M).1
    refine ⟨Ext.refl _ _, encW_ok W M 0 _ (by simp [p, loop, g1_len]), o0.mono e1, o0.mono e1,
      encW_ok W M 0 _ (by simp [p, loop, g1_len]), encW_length W M 0, encW_length W M 0,
      by simp [p, loop, g1_len], ?_⟩
    intro G hG x
    have hf : rd x G (g0 W M).2 = false := (g0_spec W M).2.2.2 G (e1.trans _ hG) x
    simp only [p, loop, encW_read W M 0 G hG x, hf]
    simp [stS]
  | succ t ih =>
    intro ht p
    obtain ⟨e, oc, ook, oal, ores, lc, lr, k, s⟩ := ih (by omega)
    set q := loop K W M t with hq
    have lq := e.len
    rw [g1_len] at lq
    obtain ⟨e', oc', ook', oal', ores', lc', lr', k', s'⟩ := cslot_spec q.1 W (encW W M K) (encW W M 2)
      (slotW W t) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 (encW_ok W M K _ (by omega))
      (encW_ok W M 2 _ (by omega)) (slotW_ok W M t (by omega) _) oc ook oal ores
      (encW_length W M K) (encW_length W M 2) (by simp [slotW]) lc lr hW
    refine ⟨e.trans _ e', oc', ook', oal', ores', lc', lr', ?_, ?_⟩
    · simp only [p, loop, ← hq]; rw [Nat.succ_mul]; omega
    · intro G hG x
      simp only [p, loop, ← hq] at hG ⊢
      rw [s' G hG x]
      have hGq : Ext (M * W) q.1 G := e'.trans _ hG
      have h1 : Ext (M * W) (g1 W M).1 G := e.trans _ hGq
      have sq := s G hGq x
      simp only [Prod.mk.injEq] at sq
      obtain ⟨sq1, sq2, sq3, sq4⟩ := sq
      rw [encW_read W M K G h1 x, encW_read W M 2 G h1 x, slotW_read W M t (by omega) G x, sq1, sq2,
        sq3, sq4]
      obtain ⟨i1, i2, i3⟩ := Inv_stS K W x t
      rw [pslot_ok K W _ _ _ _ _ (slotV_length W x t) hW hK i1 (by omega), stS_succ]

end L19


namespace L19
open WitnessIsolation.AffineCollapse

lemma sum_enc_bits : ∀ (L W n : ℕ), L ≤ W →
    ∑ j : Fin L, (if (enc W n).getD j false then 2 ^ (j : ℕ) else 0) = n % 2 ^ L := by
  intro L
  induction L with
  | zero => intro W n _; simp [Nat.mod_one]
  | succ L ih =>
    intro W n hL
    obtain ⟨W', rfl⟩ : ∃ W', W = W' + 1 := ⟨W - 1, by omega⟩
    rw [Fin.sum_univ_succ]
    simp only [enc, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, pow_zero]
    have : ∀ j : Fin L, (if (enc W' (n/2)).getD j false then 2 ^ ((j:ℕ) + 1) else 0) =
        2 * (if (enc W' (n/2)).getD j false then 2 ^ (j:ℕ) else 0) := by
      intro j; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.mul_sum, ih W' (n/2) (by omega)]
    rw [pow_succ, mul_comm (2^L) 2, Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

lemma sum_enc_bits_rev (L W n : ℕ) (hL : L ≤ W) :
    ∑ i : Fin L, (if (enc W n).getD (L - 1 - i) false then 2 ^ (L - 1 - (i : ℕ)) else 0) = n % 2 ^ L := by
  rw [← sum_enc_bits L W n hL]
  apply Fintype.sum_equiv Fin.revPerm
  intro i
  simp only [Fin.revPerm_apply, Fin.val_rev]
  rw [show L - (i + 1) = L - 1 - i by omega]

section
variable (K : ℕ)

def LL : ℕ := Nat.clog 2 (K + 1)
def WW : ℕ := LL K + 1
def MM : ℕ := 8 * K

def fin : List Gate × ℕ :=
  let p := loop K (WW K) (MM K) (MM K)
  let f1 := cLt (MM K * WW K) p.1 (g0 (WW K) (MM K)).2 p.2.1 (encW (WW K) (MM K) K)
  let f2 := gNot (MM K * WW K) f1.1 f1.2
  gAnd (MM K * WW K) f2.1 p.2.2.1 f2.2
end

lemma WW_ge (K : ℕ) (hK : 1 ≤ K) : 2 ≤ WW K := by
  unfold WW LL; have := Nat.clog_pos (b := 2) (n := K+1) (by norm_num) (by omega); omega

lemma WW_pow (K : ℕ) (hK : 1 ≤ K) : K + 2 < 2 ^ WW K := by
  unfold WW LL; rw [pow_succ]
  have := Nat.le_pow_clog (b := 2) (by norm_num) (K+1); omega

lemma LL_pow (K : ℕ) : K < 2 ^ LL K := by
  unfold LL; have := Nat.le_pow_clog (b := 2) (by norm_num) (K+1); omega

theorem fin_spec (K : ℕ) (hK : 1 ≤ K) :
    let p := loop K (WW K) (MM K) (MM K)
    Ext (MM K * WW K) [] (fin K).1 ∧ OkW (MM K * WW K) (fin K).1 (fin K).2 ∧
    OkL (MM K * WW K) (fin K).1 p.2.2.2.2 ∧ p.2.2.2.2.length = WW K ∧
    (fin K).1.length ≤ 2 + MM K * (50 * WW K + 40) + (9 * WW K + 2) ∧
    ∀ x : Bits (MM K * WW K),
      rd x (fin K).1 (fin K).2 = ((stS K (WW K) x (MM K)).2.ok && !decide ((stS K (WW K) x (MM K)).1 < K)) ∧
      p.2.2.2.2.map (rd x (fin K).1) = enc (WW K) (stS K (WW K) x (MM K)).2.res := by
  intro p
  have hW := WW_ge K hK
  have hKW := WW_pow K hK
  obtain ⟨e, oc, ook, oal, ores, lc, lr, k, s⟩ := loop_spec K (WW K) (MM K) hW hKW (MM K) le_rfl
  have lp := e.len
  rw [g1_len] at lp
  simp only [fin]
  set r := MM K * WW K
  set q := loop K (WW K) (MM K) (MM K) with hq
  have o0 : OkW r q.1 (g0 (WW K) (MM K)).2 := ((g0_spec (WW K) (MM K)).2.1.mono
    ((g1_spec (WW K) (MM K)).1)).mono e
  obtain ⟨e1, o1, k1, s1⟩ := cLt_spec q.2.1 (encW (WW K) (MM K) K) q.1 _ o0 oc
    (encW_ok _ _ K _ (by omega))
  have l1 := e1.len
  obtain ⟨e2, o2, k2, s2⟩ := gNot_spec o1
  have l2 := e2.len
  obtain ⟨e3, o3, k3, s3⟩ := gAnd_spec (ook.le (by omega)) o2
  have l3 := e3.len
  have eAll := (g1_ext (WW K) (MM K)).trans _ (e.trans _ (e1.trans _ (e2.trans _ e3)))
  refine ⟨eAll, o3, OkL.le (by omega) ores, lr, ?_, ?_⟩
  · rw [lc] at k1; omega
  · intro x
    have hG := Ext.refl r (gAnd r (gNot r (cLt r q.1 (g0 (WW K) (MM K)).2 q.2.1
      (encW (WW K) (MM K) K)).1 (cLt r q.1 (g0 (WW K) (MM K)).2 q.2.1 (encW (WW K) (MM K) K)).2).1
      q.2.2.1 (gNot r (cLt r q.1 (g0 (WW K) (MM K)).2 q.2.1 (encW (WW K) (MM K) K)).1
      (cLt r q.1 (g0 (WW K) (MM K)).2 q.2.1 (encW (WW K) (MM K) K)).2).2).1
    have h2 := e3.trans _ hG; have h1 := e2.trans _ h2; have h0 := e1.trans _ h1
    have sq := s _ h0 x
    simp only [Prod.mk.injEq] at sq
    obtain ⟨sq1, sq2, sq3, sq4⟩ := sq
    have hf : rd x _ (g0 (WW K) (MM K)).2 = false := (g0_spec (WW K) (MM K)).2.2.2 _
      ((g1_spec (WW K) (MM K)).1.trans _ (e.trans _ h0)) x
    obtain ⟨i1, -, -⟩ := Inv_stS K (WW K) x (MM K)
    refine ⟨?_, sq4⟩
    simp only [s3 _ hG x, s2 _ h2 x, s1 _ h1 x, hf, sq1, sq2, encW_read _ _ K _ (e.trans _ h0) x]
    rw [pLt_eq _ _ _ (by simp [enc_length]), bval_enc_of_lt (by omega), bval_enc_of_lt (by omega)]
    simp

end L19


namespace L19
open WitnessIsolation.AffineCollapse

lemma stS_eq_run (K W M : ℕ) (x : Bits (M * W)) :
    stS K W x M = run K (0, ⟨false, false, 0⟩)
      (fun (t : Fin M) (i : Fin W) => x (finProdFinEquiv (t, i))) := by
  unfold stS run
  congr 1
  apply List.ext_getElem
  · simp
  · intro t h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [slotV]
    · intro i j1 j2
      simp only [slotV, List.getElem_map, List.getElem_range, List.getElem_ofFn, rdIn]
      have ht : t < M := by simpa using h1
      have hi : i < W := by simpa [slotV] using j1
      have : i + W * t < M * W := by
        have : W * t + W ≤ W * M := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ht
        rw [mul_comm M W]; omega
      rw [dif_pos this]
      congr 1

end L19

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

open AppendixModels in
theorem solution :
    ∃ C : ℕ, ∀ K : ℕ, 1 ≤ K →
      (3 / 4 : ℚ) ≤ samplerEta K ∧
      ∃ (r : ℕ) (c : BoolCircuit r (1 + Nat.clog 2 (K + 1))),
        r ≤ C * K * Nat.clog 2 (K + 1) ∧
        c.size ≤ C * K * Nat.clog 2 (K + 1) ∧
        (∀ x : Qubits r, c.eval x 0 = true → sampleValue K (c.eval x) ≤ K) ∧
        ∀ k : Fin (K + 1),
          (((Finset.univ.filter (fun x : Qubits r => sampleOutput K (c.eval x) = some k)).card : ℚ) /
            (2 : ℚ) ^ r) = samplerEta K / (3 * (k.val.factorial : ℚ)) := by
  refine ⟨1200, fun K hK => ⟨?_, ?_⟩⟩
  · rw [L19.samplerEta_eq]; exact L19.eta_ge K hK
  obtain ⟨eAll, o3, ores, lr, ksz, sem⟩ := L19.fin_spec K hK
  set p := L19.loop K (L19.WW K) (L19.MM K) (L19.MM K) with hp
  have hLW : L19.LL K + 1 = L19.WW K := rfl
  have hLdef : L19.LL K = Nat.clog 2 (K + 1) := rfl
  let outs : Fin (1 + Nat.clog 2 (K + 1)) → ℕ := fun j =>
    if j.val = 0 then (L19.fin K).2 else p.2.2.2.2.getD (L19.LL K - j.val) 0
  have outs_ok : ∀ j, outs j < (L19.MM K * L19.WW K) + (L19.fin K).1.length := by
    intro j
    simp only [outs]
    split_ifs with h
    · exact o3
    · have hidx : L19.LL K - j.val < p.2.2.2.2.length := by rw [lr]; omega
      rw [List.getD_eq_getElem _ _ hidx]
      exact ores _ (List.getElem_mem hidx)
  let c : WitnessIsolation.AffineCollapse.Circuit (L19.MM K * L19.WW K) (1 + Nat.clog 2 (K + 1)) :=
    ⟨(L19.fin K).1, eAll.2 (fun i g h => by simp at h), outs, outs_ok⟩
  have hev : ∀ x j, c.eval x j = L19.rd x (L19.fin K).1 (outs j) := fun _ _ => rfl
  have hflag : ∀ x, c.eval x 0 =
      ((L19.stS K (L19.WW K) x (L19.MM K)).2.ok && !decide ((L19.stS K (L19.WW K) x (L19.MM K)).1 < K)) := by
    intro x; rw [hev]; simp only [outs, Fin.val_zero, if_true]; exact (sem x).1
  have hval : ∀ x, sampleValue K (c.eval x) =
      (L19.stS K (L19.WW K) x (L19.MM K)).2.res % 2 ^ Nat.clog 2 (K + 1) := by
    intro x
    unfold sampleValue bitsToNat
    rw [← L19.sum_enc_bits_rev (Nat.clog 2 (K + 1)) (L19.WW K) _ (by omega)]
    apply Finset.sum_congr rfl
    intro i _
    beta_reduce
    rw [hev]
    rw [show outs (Fin.natAdd 1 i) = p.2.2.2.2.getD (L19.LL K - (1 + i.val)) 0 from by
      simp only [outs, Fin.val_natAdd]; rw [if_neg (by omega)]]
    have hidx' : Nat.clog 2 (K+1) - 1 - i.val < p.2.2.2.2.length := by rw [lr]; omega
    have h3 : L19.rd x (L19.fin K).1 (p.2.2.2.2.getD (L19.LL K - (1 + i.val)) 0) =
        (p.2.2.2.2.map (L19.rd x (L19.fin K).1)).getD (Nat.clog 2 (K+1) - 1 - i.val) false := by
      rw [show L19.LL K - (1 + i.val) = Nat.clog 2 (K + 1) - 1 - i.val by omega,
        List.getD_eq_getElem _ _ hidx', List.getD_eq_getElem _ _ (by simpa using hidx'), List.getElem_map]
    rw [h3, (sem x).2]
  have hpow := L19.LL_pow K
  refine ⟨(L19.MM K * L19.WW K), c, ?_, ?_, ?_, ?_⟩
  · have hL : 1 ≤ L19.LL K := by have := L19.WW_ge K hK; omega
    have e1 : (L19.MM K * L19.WW K) = 8 * (K * L19.LL K) + 8 * K := by unfold L19.MM L19.WW; ring
    rw [e1, mul_assoc, ← hLdef]
    have : K ≤ K * L19.LL K := Nat.le_mul_of_pos_right K hL
    omega
  · have hL : 1 ≤ L19.LL K := by have := L19.WW_ge K hK; omega
    have e1 : L19.MM K * (50 * L19.WW K + 40) = 400 * (K * L19.LL K) + 720 * K := by
      unfold L19.MM L19.WW; ring
    show (L19.fin K).1.length ≤ _
    rw [mul_assoc, ← hLdef]
    rw [e1, ← hLW] at ksz
    have : K ≤ K * L19.LL K := Nat.le_mul_of_pos_right K hL
    have : L19.LL K ≤ K * L19.LL K := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · intro x hx
    rw [hflag] at hx
    obtain ⟨i1, -, i3⟩ := L19.Inv_stS K (L19.WW K) x (L19.MM K)
    simp at hx
    rw [hval]
    have := i3 hx.1
    exact le_trans (Nat.mod_le _ _) (by omega)
  · intro k
    have key : ∀ x : Qubits (L19.MM K * L19.WW K), (if sampleOutput K (c.eval x) = some k then (1:ℚ) else 0) =
        (fun cs : ℕ × L19.St => if cs.1 = K then L19.hk k.val cs.2 else 0)
          (L19.stS K (L19.WW K) x (L19.MM K)) := by
      intro x
      obtain ⟨i1, -, i3⟩ := L19.Inv_stS K (L19.WW K) x (L19.MM K)
      simp only [L19.hk]
      unfold sampleOutput
      rw [hval, hflag]
      set s := L19.stS K (L19.WW K) x (L19.MM K) with hs
      by_cases hok : s.2.ok = true
      · have hres := i3 hok
        by_cases hc : s.1 = K
        · have hpow' : K < 2 ^ Nat.clog 2 (K + 1) := L19.LL_pow K
          have hm : s.2.res % 2 ^ Nat.clog 2 (K + 1) = s.2.res := Nat.mod_eq_of_lt (by omega)
          rw [hm]
          simp only [hok, hc, lt_irrefl, decide_false, Bool.not_false, Bool.and_self, if_true,
            true_and]
          rw [dif_pos (by omega)]
          by_cases hk : s.2.res = k.val
          · rw [if_pos (by ext; simp [hk]), if_pos hk]
          · rw [if_neg (by intro h; apply hk; simpa using congrArg (fun o => (o.get!).val) h),
              if_neg hk]
        · have : s.1 < K := by omega
          simp [hok, this, hc]
      · simp [hok]
    rw [Finset.card_filter, Nat.cast_sum]
    push_cast
    rw [Finset.sum_congr rfl (fun x _ => key x)]
    simp only [L19.stS_eq_run]
    have hsum : (∑ x : Qubits (L19.MM K * L19.WW K),
        (if (L19.run K (0, ⟨false, false, 0⟩) (fun t i => x (finProdFinEquiv (t, i)))).1 = K then
          L19.hk k.val (L19.run K (0, ⟨false, false, 0⟩) (fun t i => x (finProdFinEquiv (t, i)))).2
        else 0 : ℚ)) = ∑ y : Fin (L19.MM K) → Fin (L19.WW K) → Bool,
        (if (L19.run K (0, ⟨false, false, 0⟩) y).1 = K then
          L19.hk k.val (L19.run K (0, ⟨false, false, 0⟩) y).2 else 0) :=
      Fintype.sum_equiv ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
        (Equiv.curry _ _ _)) _ _ (fun x => rfl)
    rw [hsum]
    have hbW : ∀ c < K, L19.bW c ≤ L19.WW K := by
      intro c hc
      unfold L19.bW
      rw [Nat.clog_le_iff_le_pow (by norm_num)]
      have := L19.eV_le c K hc; have := L19.WW_pow K hK; omega
    rw [L19.count K (L19.WW K) hbW (L19.hk k.val) (L19.MM K) 0 _ (Nat.zero_le _)]
    rw [Nat.sub_zero, L19.Ef_total K k.val hK (by omega)]
    unfold L19.MM at *
    rw [← L19.samplerEta_eq]
    rw [← pow_mul, mul_comm (L19.WW K) (8 * K)]
    have : (2:ℚ) ^ (8 * K * L19.WW K) ≠ 0 := by positivity
    field_simp

