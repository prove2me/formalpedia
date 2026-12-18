-- Prove2me | solution 1 for OptLindbladSim.proposition_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:00:15.979107+00:00
-- url     : https://prove2.me/submissions/e9e6b0ef-0405-4882-9a17-def82fc876c4

import Theorems.hex_3a.hex_da.Thm_OptLindbladSim_lemma_A_1
import Theorems.hex_6a.hex_49.Thm_OptLindbladSim_proposition_A_2

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim
open LindbladQueryOptimal.Simulation
open scoped Matrix.Norms.L2Operator

namespace W62

section Words

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The ordered product `X_L ⋯ X_1` of a word given as a list (first letter applied first). -/
def wlp (a : Fin 3 → Matrix n n ℂ) (l : List (Fin 3)) : Matrix n n ℂ := (l.map a).reverse.prod

lemma lp_nil (a : Fin 3 → Matrix n n ℂ) : wlp a [] = 1 := by simp [wlp]

lemma lp_append (a : Fin 3 → Matrix n n ℂ) (l₁ l₂ : List (Fin 3)) :
    wlp a (l₁ ++ l₂) = wlp a l₂ * wlp a l₁ := by
  simp [wlp, List.map_append, List.reverse_append, List.prod_append]

lemma lp_cons (a : Fin 3 → Matrix n n ℂ) (c : Fin 3) (l : List (Fin 3)) :
    wlp a (c :: l) = wlp a l * a c := by
  have : c :: l = [c] ++ l := rfl
  rw [this, lp_append]
  simp [wlp]

lemma lp_replicate (a : Fin 3 → Matrix n n ℂ) (k : ℕ) (c : Fin 3) :
    wlp a (List.replicate k c) = a c ^ k := by
  simp [wlp, List.map_replicate, List.reverse_replicate, List.prod_replicate]

/-- Number of nonzero letters. -/
def nz (l : List (Fin 3)) : ℕ := l.countP (fun c => c ≠ 0)

lemma nz_append (l₁ l₂ : List (Fin 3)) : nz (l₁ ++ l₂) = nz l₁ + nz l₂ := by
  simp [nz, List.countP_append]

lemma pow_sum_words (a : Fin 3 → Matrix n n ℂ) (k : ℕ) :
    (∑ c, a c) ^ k = ∑ w : Fin k → Fin 3, wlp a (List.ofFn w) := by
  induction k with
  | zero => simp [lp_nil]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin 3)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro w _
    simp [Fin.consEquiv, List.ofFn_succ, lp_cons]

/-- A decomposition of `Y` as a sum of at most `90^k` word products, each word having at least
`k` nonzero letters and length at most `4k`. -/
def Dec (a : Fin 3 → Matrix n n ℂ) (k : ℕ) (Y : Matrix n n ℂ) : Prop :=
  ∃ (N : ℕ) (L : Fin N → List (Fin 3)), N ≤ 90 ^ k ∧
    (∀ i, k ≤ nz (L i) ∧ (L i).length ≤ 4 * k) ∧ Y = ∑ i, wlp a (L i)

lemma Dec_zero (a : Fin 3 → Matrix n n ℂ) : Dec a 0 1 :=
  ⟨1, fun _ => [], by simp, fun _ => by simp [nz], by simp [lp_nil]⟩

lemma Dec_mul (a : Fin 3 → Matrix n n ℂ) (k : ℕ) (Y Z : Matrix n n ℂ) (hY : Dec a k Y)
    (hZ : Dec a 1 Z) : Dec a (k + 1) (Z * Y) := by
  obtain ⟨N, L, hN, hL, rfl⟩ := hY
  obtain ⟨N', L', hN', hL', rfl⟩ := hZ
  refine ⟨N' * N, fun i => L ((finProdFinEquiv.symm i).2) ++ L' ((finProdFinEquiv.symm i).1),
    ?_, ?_, ?_⟩
  · calc N' * N ≤ 90 ^ 1 * 90 ^ k := Nat.mul_le_mul hN' hN
      _ = 90 ^ (k + 1) := by ring
  · intro i
    have h1 := hL ((finProdFinEquiv.symm i).2)
    have h2 := hL' ((finProdFinEquiv.symm i).1)
    rw [nz_append, List.length_append]
    constructor <;> omega
  · rw [Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    simp [lp_append]

lemma Dec_pow (a : Fin 3 → Matrix n n ℂ) (Z : Matrix n n ℂ) (hZ : Dec a 1 Z) (k : ℕ) :
    Dec a k (Z ^ k) := by
  induction k with
  | zero => simpa using Dec_zero a
  | succ k ih =>
    rw [pow_succ']
    exact Dec_mul a k _ _ ih hZ

lemma sum_erase_zero (a : Fin 3 → Matrix n n ℂ) (k : ℕ) :
    ∑ w : Fin k → Fin 3, wlp a (List.ofFn w) =
      a 0 ^ k + ∑ w ∈ (Finset.univ : Finset (Fin k → Fin 3)).erase 0, wlp a (List.ofFn w) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k → Fin 3))]
  congr 1
  have : List.ofFn (0 : Fin k → Fin 3) = List.replicate k 0 := List.ofFn_const k 0
  rw [this, lp_replicate]

lemma nz_ofFn_pos (k : ℕ) (w : Fin k → Fin 3) (hw : w ≠ 0) : 1 ≤ nz (List.ofFn w) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  unfold nz
  have : 0 < List.countP (fun c : Fin 3 => decide (c ≠ 0)) (List.ofFn w) := by
    rw [List.countP_pos_iff]
    exact ⟨w i, List.mem_ofFn.mpr ⟨i, rfl⟩, by simpa using hi⟩
  omega

/-- Enumerating a finset sum by `Fin`. -/
lemma sum_fin_enum {α : Type} [DecidableEq α] (s : Finset α) (f : α → Matrix n n ℂ) :
    ∑ x ∈ s, f x = ∑ i : Fin s.card, f (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s f]
  exact (Equiv.sum_comp s.equivFin.symm (fun x => f x)).symm

lemma Dec_p (a : Fin 3 → Matrix n n ℂ) (h0 : a 0 ^ 2 + a 0 ^ 4 = 0) :
    Dec a 1 ((∑ c, a c) ^ 2 + (∑ c, a c) ^ 4) := by
  set s2 := (Finset.univ : Finset (Fin 2 → Fin 3)).erase 0
  set s4 := (Finset.univ : Finset (Fin 4 → Fin 3)).erase 0
  have hc2 : s2.card ≤ 9 := by
    calc s2.card ≤ (Finset.univ : Finset (Fin 2 → Fin 3)).card := Finset.card_erase_le
      _ = 9 := by simp [Finset.card_univ]
  have hc4 : s4.card ≤ 81 := by
    calc s4.card ≤ (Finset.univ : Finset (Fin 4 → Fin 3)).card := Finset.card_erase_le
      _ = 81 := by simp [Finset.card_univ]
  refine ⟨s2.card + s4.card, Fin.append (fun i => List.ofFn (s2.equivFin.symm i).1)
    (fun j => List.ofFn (s4.equivFin.symm j).1), by omega, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      have hm := (s2.equivFin.symm i).2
      have hne : (s2.equivFin.symm i).1 ≠ 0 := (Finset.mem_erase.mp hm).1
      exact ⟨nz_ofFn_pos 2 _ hne, by simp⟩
    · rw [Fin.append_right]
      have hm := (s4.equivFin.symm j).2
      have hne : (s4.equivFin.symm j).1 ≠ 0 := (Finset.mem_erase.mp hm).1
      exact ⟨nz_ofFn_pos 4 _ hne, by simp⟩
  · rw [pow_sum_words, pow_sum_words, sum_erase_zero, sum_erase_zero, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [sum_fin_enum s2, sum_fin_enum s4]
    have : a 0 ^ 2 + ∑ i : Fin s2.card, wlp a (List.ofFn (s2.equivFin.symm i).1) +
        (a 0 ^ 4 + ∑ i : Fin s4.card, wlp a (List.ofFn (s4.equivFin.symm i).1)) =
        (a 0 ^ 2 + a 0 ^ 4) + (∑ i : Fin s2.card, wlp a (List.ofFn (s2.equivFin.symm i).1) +
          ∑ i : Fin s4.card, wlp a (List.ofFn (s4.equivFin.symm i).1)) := by abel
    rw [this, h0, zero_add]

end Words

section Analytic

lemma choose_bound (J r : ℕ) (hr : r ≤ J) :
    (((J + r).choose r : ℕ) : ℝ) ≤ (2 * Real.exp 1 * J / r) ^ r := by
  rcases Nat.eq_zero_or_pos r with h0 | hpos
  · subst h0; simp
  have hrR : (0 : ℝ) < r := by exact_mod_cast hpos
  have h1 : (((J + r).choose r : ℕ) : ℝ) ≤ ((J + r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) :=
    Nat.choose_le_pow_div r (J + r)
  have hfact : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have h2 : ((J + r : ℕ) : ℝ) ^ r ≤ (2 * (J : ℝ)) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    have : ((J + r : ℕ) : ℝ) = (J : ℝ) + r := by push_cast; ring
    rw [this]
    have : (r : ℝ) ≤ J := by exact_mod_cast hr
    linarith
  have h3 : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp r := Real.pow_div_factorial_le_exp _ hrR.le r
  have h3' : (1 : ℝ) / (r.factorial : ℝ) ≤ Real.exp r / (r : ℝ) ^ r := by
    have hrr : (0 : ℝ) < (r : ℝ) ^ r := pow_pos hrR r
    rw [div_le_div_iff₀ hfact hrr]
    rw [div_le_iff₀ hfact] at h3
    linarith
  have hexp : Real.exp (r : ℝ) = Real.exp 1 ^ r := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc (((J + r).choose r : ℕ) : ℝ) ≤ ((J + r : ℕ) : ℝ) ^ r / (r.factorial : ℝ) := h1
    _ ≤ (2 * (J : ℝ)) ^ r / (r.factorial : ℝ) := by gcongr
    _ = (2 * (J : ℝ)) ^ r * (1 / (r.factorial : ℝ)) := by ring
    _ ≤ (2 * (J : ℝ)) ^ r * (Real.exp r / (r : ℝ) ^ r) := by gcongr
    _ = (2 * Real.exp 1 * J / r) ^ r := by
        rw [hexp, div_pow, mul_pow, mul_pow]; ring

lemma pow_eq_exp_log (x : ℝ) (hx : 0 < x) (k : ℕ) : x ^ k = Real.exp (k * Real.log x) := by
  rw [← Real.log_pow, Real.exp_log (pow_pos hx k)]

lemma jensen_bound (r u : ℕ) :
    (((r + 2 * u : ℕ) : ℝ) / 4) ^ (r + 2 * u) ≤ ((r : ℝ) / 2) ^ r * (u : ℝ) ^ (2 * u) := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    simp only [zero_add, pow_zero, one_mul, Nat.cast_mul, Nat.cast_ofNat]
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg u
    linarith
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    simp only [mul_zero, add_zero, pow_zero, mul_one]
    apply pow_le_pow_left₀ (by positivity)
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  have ha : (0 : ℝ) < (r : ℝ) / 2 := by
    have : (0 : ℝ) < r := by exact_mod_cast hr
    linarith
  have hb : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr ha.le) (Set.mem_Ici.mpr hb.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hm : (((r + 2 * u : ℕ) : ℝ) / 4) = 1 / 2 * ((r : ℝ) / 2) + 1 / 2 * (u : ℝ) := by
    push_cast; ring
  have hpos : (0 : ℝ) < ((r + 2 * u : ℕ) : ℝ) / 4 := by rw [hm]; positivity
  rw [pow_eq_exp_log _ hpos, pow_eq_exp_log _ ha, pow_eq_exp_log _ hb, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hm]
  have hcast : ((r + 2 * u : ℕ) : ℝ) = 4 * (1 / 2 * ((r : ℝ) / 2) + 1 / 2 * (u : ℝ)) := by
    push_cast; ring
  rw [hcast]
  push_cast
  nlinarith [hconv]

lemma key_bound (θ τ : ℝ) (J q r u : ℕ) (hθ0 : 0 ≤ θ) (hτ : 0 ≤ τ)
    (hθ : (J : ℝ) * θ ≤ 2 * τ) (hr : r ≤ J) (hu : u ≤ J) (hru : 2 * q ≤ r + u)
    (hτq : 8 * Real.exp 1 * τ ≤ q) (hq : 1 ≤ q) :
    θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt (((J + r).choose r : ℕ) : ℝ) *
      (((J + u).choose u : ℕ) : ℝ) ≤ (8 * Real.exp 1 * τ / q) ^ q := by
  set C1 : ℝ := (((J + r).choose r : ℕ) : ℝ) with hC1
  set C2 : ℝ := (((J + u).choose u : ℕ) : ℝ) with hC2
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have hC1n : 0 ≤ C1 := Nat.cast_nonneg _
  have hC2n : 0 ≤ C2 := Nat.cast_nonneg _
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set m := r + 2 * u with hmdef
  have hm2q : 2 * q ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) * q ≤ m := by exact_mod_cast hm2q
    linarith
  -- squares
  have hB0 : 0 ≤ θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt C1 * C2 := by positivity
  have hsq : (θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt C1 * C2) ^ 2 = θ ^ m * C1 * C2 ^ 2 := by
    have h1 : (θ ^ ((r : ℝ) / 2 + (u : ℝ))) ^ 2 = θ ^ m := by
      rw [← Real.rpow_natCast (θ ^ ((r : ℝ) / 2 + (u : ℝ))) 2, ← Real.rpow_mul hθ0,
        ← Real.rpow_natCast θ m]
      congr 1
      rw [hmdef]; push_cast; ring
    rw [mul_pow, mul_pow, h1, Real.sq_sqrt hC1n]
  have hch1 := choose_bound J r hr
  have hch2 := choose_bound J u hu
  have step1 : θ ^ m * C1 * C2 ^ 2 ≤
      (2 * e * J * θ / r) ^ r * (2 * e * J * θ / u) ^ (2 * u) := by
    have hθm : θ ^ m = θ ^ r * (θ ^ u) ^ 2 := by
      rw [hmdef, pow_add, ← pow_mul]; ring_nf
    rw [hθm]
    have e1 : (2 * e * J * θ / r) ^ r = θ ^ r * (2 * e * J / r) ^ r := by
      rw [← mul_pow]; congr 1; ring
    have e2 : (2 * e * J * θ / u) ^ (2 * u) = (θ ^ u) ^ 2 * ((2 * e * J / u) ^ u) ^ 2 := by
      rw [mul_comm 2 u, pow_mul, ← mul_pow, ← mul_pow]; congr 2; ring
    rw [e1, e2]
    have hθr : 0 ≤ θ ^ r := pow_nonneg hθ0 r
    have hθu : 0 ≤ (θ ^ u) ^ 2 := by positivity
    calc θ ^ r * (θ ^ u) ^ 2 * C1 * C2 ^ 2 = (θ ^ r * C1) * ((θ ^ u) ^ 2 * C2 ^ 2) := by ring
      _ ≤ (θ ^ r * (2 * e * J / r) ^ r) * ((θ ^ u) ^ 2 * ((2 * e * J / u) ^ u) ^ 2) := by
          gcongr
      _ = θ ^ r * (2 * e * J / r) ^ r * ((θ ^ u) ^ 2 * ((2 * e * J / u) ^ u) ^ 2) := by ring
  have step2 : (2 * e * J * θ / r) ^ r * (2 * e * J * θ / u) ^ (2 * u) ≤
      (4 * e * τ / r) ^ r * (4 * e * τ / u) ^ (2 * u) := by
    have hb : 2 * e * J * θ ≤ 4 * e * τ := by nlinarith
    have hb0 : 0 ≤ 2 * e * J * θ := by positivity
    gcongr
  have step3 : (4 * e * τ / r) ^ r * (4 * e * τ / u) ^ (2 * u) =
      (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u)) := by
    rw [div_pow, div_pow, hmdef, pow_add]; field_simp
  have hjen := jensen_bound r u
  have hden : (((m : ℕ) : ℝ) / 4) ^ m ≤ (r : ℝ) ^ r * (u : ℝ) ^ (2 * u) := by
    calc (((m : ℕ) : ℝ) / 4) ^ m ≤ ((r : ℝ) / 2) ^ r * (u : ℝ) ^ (2 * u) := hjen
      _ ≤ (r : ℝ) ^ r * (u : ℝ) ^ (2 * u) := by
          gcongr
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
  have hdenpos : (0 : ℝ) < (((m : ℕ) : ℝ) / 4) ^ m := by positivity
  have step4 : (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u)) ≤
      (16 * e * τ / m) ^ m := by
    calc (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u))
        ≤ (4 * e * τ) ^ m / ((((m : ℕ) : ℝ) / 4) ^ m) := by
          apply div_le_div_of_nonneg_left (by positivity) hdenpos hden
      _ = (16 * e * τ / m) ^ m := by
          rw [← div_pow]; congr 1; field_simp; ring
  have step5 : (16 * e * τ / m) ^ m ≤ (8 * e * τ / q) ^ (2 * q) := by
    have hb1 : 16 * e * τ / m ≤ 8 * e * τ / q := by
      rw [div_le_div_iff₀ hmpos (by linarith)]
      have : (2 : ℝ) * q ≤ m := by exact_mod_cast hm2q
      nlinarith [mul_nonneg he0.le hτ]
    have hb2 : 8 * e * τ / q ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have hb3 : 0 ≤ 16 * e * τ / m := by positivity
    calc (16 * e * τ / m) ^ m ≤ (8 * e * τ / q) ^ m := by gcongr
      _ ≤ (8 * e * τ / q) ^ (2 * q) := pow_le_pow_of_le_one (by positivity) hb2 hm2q
  have hfinal : (θ ^ ((r : ℝ) / 2 + (u : ℝ)) * Real.sqrt C1 * C2) ^ 2 ≤
      ((8 * e * τ / q) ^ q) ^ 2 := by
    rw [hsq, ← pow_mul, mul_comm q 2]
    calc θ ^ m * C1 * C2 ^ 2 ≤ (2 * e * J * θ / r) ^ r * (2 * e * J * θ / u) ^ (2 * u) := step1
      _ ≤ (4 * e * τ / r) ^ r * (4 * e * τ / u) ^ (2 * u) := step2
      _ = (4 * e * τ) ^ m / ((r : ℝ) ^ r * (u : ℝ) ^ (2 * u)) := step3
      _ ≤ (16 * e * τ / m) ^ m := step4
      _ ≤ (8 * e * τ / q) ^ (2 * q) := step5
  have hR0 : 0 ≤ (8 * e * τ / q) ^ q := by positivity
  exact (pow_le_pow_iff_left₀ hB0 hR0 two_ne_zero).mp hfinal

end Analytic

section Conv

lemma card_filter_get (l : List (Fin 3)) (c : Fin 3) :
    (Finset.univ.filter fun i : Fin l.length => l.get i = c).card = l.count c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Finset.card_filter]
    erw [Fin.sum_univ_succ]
    rw [List.count_cons]
    rw [Finset.card_filter] at ih
    simp only [List.length_cons, List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    rw [ih]
    by_cases h : x = c
    · simp [h]; ring
    · simp [h]

lemma nz_eq_count (l : List (Fin 3)) : nz l = l.count 1 + l.count 2 := by
  induction l with
  | nil => simp [nz]
  | cons x xs ih =>
    unfold nz at ih ⊢
    rw [List.countP_cons, ih, List.count_cons, List.count_cons]
    fin_cases x <;> simp <;> omega

lemma ofFn_letter_eq {n : Type} (a : Fin 3 → Matrix n n ℂ) (l : List (Fin 3)) :
    (List.ofFn fun i : Fin l.length => a (l.get i)) = l.map a := by
  have : (fun i : Fin l.length => a (l.get i)) = a ∘ l.get := rfl
  rw [this, ← List.map_ofFn, List.ofFn_get]

end Conv

lemma spectral_eq'' {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (A : Matrix a b ℂ) :
    spectral A = ‖A‖ := by
  unfold spectral
  congr

lemma theta_bounds (δ αH αB : ℝ) (hδ : 0 ≤ δ) (hαH : 0 < αH) :
    0 ≤ thetaP (muP (kappa δ αH) (betaP δ αB)) ∧
      thetaP (muP (kappa δ αH) (betaP δ αB)) ≤ 2 * (alphaTot αH αB * δ) := by
  have hκ : kappa δ αH ^ 2 = δ * αH / 2 := by
    unfold kappa; rw [Real.sq_sqrt (by positivity)]
  have hβ : betaP δ αB ^ 2 = δ * αB ^ 2 / 4 := by
    unfold betaP; rw [div_pow, mul_pow, Real.sq_sqrt hδ]; ring
  have hμ : muP (kappa δ αH) (betaP δ αB) = δ * αH / 2 + δ * αB ^ 2 / 4 := by
    unfold muP; rw [hκ, hβ]
  set μ := muP (kappa δ αH) (betaP δ αB) with hμdef
  have hμ0 : 0 ≤ μ := by rw [hμ]; positivity
  have hθ : thetaP μ = 4 * μ / (1 + μ) ^ 2 := by
    unfold thetaP dP
    field_simp
    ring
  rw [hθ]
  constructor
  · positivity
  · have h1 : 4 * μ / (1 + μ) ^ 2 ≤ 4 * μ := by
      apply div_le_self (by positivity)
      nlinarith
    have h2 : 4 * μ ≤ 2 * (alphaTot αH αB * δ) := by
      rw [hμ]; unfold alphaTot; nlinarith [sq_nonneg αB]
    linarith

end W62

open W62 in
theorem solution {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
    [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ} (J : ℕ) (oH : AH) (oB : AB)
    (t αH αB : ℝ) (ht : 0 ≤ t) (hαH : 0 < αH) (hαB : 0 < αB) (q : ℕ) (hq : 1 ≤ q)
    (hαδ : alphaTot αH αB * (t / J) ≤ 1 / 2) (hJq : 8 * q ≤ J)
    (hqτ : C0 * (alphaTot αH αB * t) ≤ q)
    (H : Op ι) (L : Fin m → Op ι) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι))
    (hUH : IsHermBlockEnc oH αH UH H) (hUB : IsJumpEnc oB αB UB L) :
    spectral (Polynomial.aeval (S11 J oH oB (t / J) αH αB UH UB) (FPoly q)) ≤
      (C0 * (alphaTot αH αB * t) / q) ^ q := by
  have hJ : 1 ≤ J := by omega
  have hJR : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  set δ := t / (J : ℝ) with hδdef
  have hδ : 0 ≤ δ := div_nonneg ht hJR.le
  obtain ⟨hp0, -, hΔ, -, -⟩ :=
    lemma_A_1 J hJ oH oB δ αH αB hδ hαH hαB hαδ H L UH UB hUH hUB
  set a : Fin 3 → Matrix (KIdx J m AH AB ι) (KIdx J m AH AB ι) ℂ :=
    fun c => letterOp J oH oB δ αH αB UH UB c with ha
  have ha0 : a 0 = S11zero J oH oB UH UB := by simp [ha, letterOp]
  have ha1 : a 1 = Delta1 J oH oB δ αH αB UH UB := by simp [ha, letterOp]
  have ha2 : a 2 = Delta0 J oH oB δ αH αB UH UB := by simp [ha, letterOp]
  have hX : S11 J oH oB δ αH αB UH UB = ∑ c, a c := by
    rw [Fin.sum_univ_three, ha0, ha1, ha2, add_assoc, ← hΔ]
    unfold Delta
    abel
  have h0 : a 0 ^ 2 + a 0 ^ 4 = 0 := by
    rw [ha0]
    have hp := hp0
    simp only [pPoly, map_mul, map_add, map_one, map_pow, Polynomial.aeval_X] at hp
    calc S11zero J oH oB UH UB ^ 2 + S11zero J oH oB UH UB ^ 4 =
        S11zero J oH oB UH UB ^ 2 * (1 + S11zero J oH oB UH UB ^ 2) := by
          rw [mul_add, mul_one, ← pow_add]
      _ = 0 := hp
  set X := ∑ c, a c with hXdef
  have hF : Polynomial.aeval X (FPoly q) = ((1 / 2 : ℝ) ^ (2 * q)) • (X ^ 2 + X ^ 4) ^ (2 * q) := by
    simp only [FPoly, pPoly, map_pow, map_mul, map_add, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, smul_pow, mul_add, mul_one, ← pow_add]
  obtain ⟨N, Ls, hN, hLs, hsum⟩ := Dec_pow a _ (Dec_p a h0) (2 * q)
  set τ := alphaTot αH αB * t with hτdef
  have hτ0 : 0 ≤ τ := by rw [hτdef]; unfold alphaTot; positivity
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hC0 : C0 = 20736 * (8 * Real.exp 1) := by unfold C0; ring
  have hτq : 8 * Real.exp 1 * τ ≤ q := by
    have : 8 * Real.exp 1 * τ ≤ C0 * τ := by
      rw [hC0]; nlinarith [mul_nonneg he0.le hτ0]
    linarith
  obtain ⟨hθ0, hθ1⟩ := theta_bounds δ αH αB hδ hαH
  set θ := thetaP (muP (kappa δ αH) (betaP δ αB)) with hθdef
  have hJθ : (J : ℝ) * θ ≤ 2 * τ := by
    have h1 : (J : ℝ) * θ ≤ J * (2 * (alphaTot αH αB * δ)) := by gcongr
    have h2 : (J : ℝ) * (2 * (alphaTot αH αB * δ)) = 2 * τ := by
      rw [hτdef, hδdef]; field_simp
    linarith
  have hword : ∀ i, ‖wlp a (Ls i)‖ ≤ (8 * Real.exp 1 * τ / q) ^ q := by
    intro i
    obtain ⟨hnz, hlen⟩ := hLs i
    have hA2 := proposition_A_2 J hJ oH oB δ αH αB hδ hαH hαB hαδ H L UH UB hUH hUB
      (fun j : Fin (Ls i).length => (Ls i).get j)
    rw [card_filter_get, card_filter_get, spectral_eq''] at hA2
    have hwp : wordProd J oH oB δ αH αB UH UB (fun j : Fin (Ls i).length => (Ls i).get j) =
        wlp a (Ls i) := by
      unfold wordProd wlp
      rw [ofFn_letter_eq (fun c => letterOp J oH oB δ αH αB UH UB c) (Ls i)]
    rw [hwp] at hA2
    refine hA2.trans ?_
    have hc1 : (Ls i).count 1 ≤ (Ls i).length := List.count_le_length
    have hc2 : (Ls i).count 2 ≤ (Ls i).length := List.count_le_length
    have hnz' := nz_eq_count (Ls i)
    exact key_bound θ τ J q _ _ hθ0 hτ0 hJθ (by omega) (by omega) (by omega) hτq hq
  rw [spectral_eq'', hX, hF, hsum]
  have hsmul : ∀ (r : ℝ) (M : Matrix (KIdx J m AH AB ι) (KIdx J m AH AB ι) ℂ),
      r • M = (r : ℂ) • M := by
    intro r M; ext i j; simp
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsumle : ‖∑ i, wlp a (Ls i)‖ ≤ (N : ℝ) * (8 * Real.exp 1 * τ / q) ^ q := by
    calc ‖∑ i, wlp a (Ls i)‖ ≤ ∑ i, ‖wlp a (Ls i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (8 * Real.exp 1 * τ / q) ^ q := Finset.sum_le_sum (fun i _ => hword i)
      _ = (N : ℝ) * (8 * Real.exp 1 * τ / q) ^ q := by simp
  have hNR : (N : ℝ) ≤ 90 ^ (2 * q) := by exact_mod_cast hN
  have hb0 : 0 ≤ (8 * Real.exp 1 * τ / q) ^ q := by positivity
  calc (1 / 2 : ℝ) ^ (2 * q) * ‖∑ i, wlp a (Ls i)‖
      ≤ (1 / 2 : ℝ) ^ (2 * q) * ((N : ℝ) * (8 * Real.exp 1 * τ / q) ^ q) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ (2 * q) * (90 ^ (2 * q) * (8 * Real.exp 1 * τ / q) ^ q) := by gcongr
    _ = 2025 ^ q * (8 * Real.exp 1 * τ / q) ^ q := by
        have h2025 : (1 / 2 : ℝ) ^ (2 * q) * 90 ^ (2 * q) = 2025 ^ q := by
          rw [pow_mul, pow_mul, ← mul_pow]; norm_num
        rw [← h2025]; ring
    _ ≤ 20736 ^ q * (8 * Real.exp 1 * τ / q) ^ q := by
        gcongr; norm_num
    _ = (C0 * τ / q) ^ q := by
        rw [← mul_pow, hC0]; congr 1; ring
