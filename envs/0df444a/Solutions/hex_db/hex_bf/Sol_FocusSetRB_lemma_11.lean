-- Prove2me | solution 1 for FocusSetRB.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T16:59:45.851479+00:00
-- url     : https://prove2.me/submissions/6f47ac83-d4ec-429d-9e74-5aa34c98ba62

import Mathlib
import Definitions.hex_1c.hex_cb.Def_FocusSetRB_LPFeasible
import Definitions.hex_7e.hex_d7.Def_FocusSetRB_IsAperiodicUnichain
import Definitions.hex_e1.hex_e6.Def_FocusSetRB_W

open FocusSetRB Matrix Finset YoungConventions.Perturbed

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma piBar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    0 ≤ piBar y s a := by
  unfold piBar
  split_ifs with h
  · exact div_nonneg (hy0 s a) h.le
  · norm_num

private lemma piBar_sum_one {y : S → Bool → ℝ} (s : S) :
    ∑ a : Bool, piBar y s a = 1 := by
  rw [Fintype.sum_bool]
  unfold piBar
  split_ifs with h
  · rw [← add_div, add_comm (y s true), div_self h.ne']
  · norm_num

private lemma muStar_nonneg {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) :
    0 ≤ muStar y s :=
  add_nonneg (hy0 s false) (hy0 s true)

private lemma muStar_sum_one {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∑ s : S, muStar y s = 1 := by
  have h := hF.2.2.1
  simpa [muStar, Fintype.sum_bool, add_comm] using h

private lemma muStar_mul_piBar {y : S → Bool → ℝ} (hy0 : ∀ s a, 0 ≤ y s a) (s : S) (a : Bool) :
    muStar y s * piBar y s a = y s a := by
  unfold muStar piBar
  split_ifs with h
  · field_simp [h.ne']
  · have h0 : y s false + y s true = 0 := le_antisymm (not_lt.mp h) (add_nonneg (hy0 s false) (hy0 s true))
    have hf : y s false = 0 := by linarith [hy0 s false, hy0 s true]
    have ht : y s true = 0 := by linarith [hy0 s false, hy0 s true]
    cases a <;> simp [hf, ht]

private lemma Ppi_nonneg (M : SingleArmMDP S) {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a) (s s' : S) : 0 ≤ Ppi M y s s' := by
  unfold Ppi
  simp only [of_apply]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (piBar_nonneg hy0 s a) (M.P_nonneg s a s')

private lemma Ppi_row_sum (M : SingleArmMDP S) (y : S → Bool → ℝ) (s : S) :
    ∑ s', Ppi M y s s' = 1 := by
  unfold Ppi
  simp only [of_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, M.P_sum_one, mul_one]
  exact piBar_sum_one s

private lemma Ppi_pow_nonneg (M : SingleArmMDP S) {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a) : ∀ (n : ℕ) (s s' : S), 0 ≤ (Ppi M y ^ n) s s'
  | 0, s, s' => by
      simp only [pow_zero, one_apply]
      split_ifs <;> norm_num
  | n + 1, s, s' => by
      rw [pow_succ, mul_apply]
      exact Finset.sum_nonneg fun t _ => mul_nonneg (Ppi_pow_nonneg M hy0 n s t) (Ppi_nonneg M hy0 t s')

private lemma Ppi_pow_row_sum (M : SingleArmMDP S) (y : S → Bool → ℝ) :
    ∀ (n : ℕ) (s : S), ∑ s', (Ppi M y ^ n) s s' = 1
  | 0, s => by simp [one_apply]
  | n + 1, s => by
      simp_rw [pow_succ, mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Ppi_row_sum, mul_one]
      exact Ppi_pow_row_sum M y n s

private lemma muStar_stationary {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) (s : S) :
    ∑ s', muStar y s' * Ppi M y s' s = muStar y s := by
  have hy0 := hF.2.2.2
  calc ∑ s', muStar y s' * Ppi M y s' s
      = ∑ s', ∑ a : Bool, (muStar y s' * piBar y s' a) * M.P s' a s := by
          refine Finset.sum_congr rfl fun s' _ => ?_
          simp only [Ppi, of_apply, Finset.mul_sum, mul_assoc]
    _ = ∑ s', ∑ a : Bool, y s' a * M.P s' a s := by
          refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a _ => ?_
          rw [muStar_mul_piBar hy0]
    _ = ∑ a : Bool, y s a := hF.2.1 s
    _ = muStar y s := by simp [muStar, add_comm]

private lemma Ppi_mul_Xi (M : SingleArmMDP S) (y : S → Bool → ℝ) :
    Ppi M y * Xi y = Xi y := by
  ext s s'
  simp only [mul_apply, Xi, of_apply, ← Finset.sum_mul, Ppi_row_sum, one_mul]

private lemma Xi_mul_Ppi {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : Xi y * Ppi M y = Xi y := by
  ext s s'
  simp only [mul_apply, Xi, of_apply]
  exact muStar_stationary hF s'

private lemma Xi_mul_Xi {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : Xi y * Xi y = Xi y := by
  ext s s'
  simp only [mul_apply, Xi, of_apply, ← Finset.sum_mul, muStar_sum_one hF, one_mul]

private lemma Ppi_pow_mul_Xi (M : SingleArmMDP S) (y : S → Bool → ℝ) :
    ∀ n : ℕ, Ppi M y ^ n * Xi y = Xi y
  | 0 => by simp
  | n + 1 => by rw [pow_succ', Matrix.mul_assoc, Ppi_pow_mul_Xi M y n, Ppi_mul_Xi]

private lemma sub_Xi_pow {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) : ∀ {k : ℕ}, 1 ≤ k → (Ppi M y - Xi y) ^ k = Ppi M y ^ k - Xi y
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, sub_Xi_pow hF (Nat.succ_le_succ (Nat.zero_le k))]
      rw [sub_mul, mul_sub, mul_sub, Ppi_pow_mul_Xi, Xi_mul_Ppi hF, Xi_mul_Xi hF, ← pow_succ]
      abel

private lemma sub_Xi_pow_mul_Xi {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) {k : ℕ} (hk : 1 ≤ k) :
    (Ppi M y - Xi y) ^ k * Xi y = 0 := by
  rw [sub_Xi_pow hF hk, sub_mul, Ppi_pow_mul_Xi, Xi_mul_Xi hF, sub_self]

private lemma sub_Xi_pow_add_eq_mul_Ppi_pow {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (Ppi M y - Xi y) ^ (k + m) = (Ppi M y - Xi y) ^ k * Ppi M y ^ m := by
  cases m with
  | zero => simp
  | succ m =>
      rw [pow_add, sub_Xi_pow hF (Nat.succ_le_succ (Nat.zero_le m)), mul_sub,
        sub_Xi_pow_mul_Xi hF hk, sub_zero]

private lemma reaches_refl (Q : Matrix S S ℝ) (x : S) : Reaches Q x x :=
  ⟨0, by simp [one_apply]⟩

private lemma reaches_trans {Q : Matrix S S ℝ} (hQ : ∀ s t, 0 ≤ Q s t)
    {x y z : S} (hxy : Reaches Q x y) (hyz : Reaches Q y z) : Reaches Q x z := by
  obtain ⟨m, hm⟩ := hxy
  obtain ⟨n, hn⟩ := hyz
  have hpow : ∀ k a b, 0 ≤ (Q ^ k) a b := by
    intro k
    induction k with
    | zero =>
        intro a b; simp only [pow_zero, one_apply]; split_ifs <;> norm_num
    | succ k ih =>
        intro a b; rw [pow_succ, mul_apply]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (ih a w) (hQ w b)
  refine ⟨m + n, ?_⟩
  rw [pow_add, mul_apply]
  calc 0 < (Q ^ m) x y * (Q ^ n) y z := mul_pos hm hn
    _ ≤ ∑ w : S, (Q ^ m) x w * (Q ^ n) w z :=
        Finset.single_le_sum (fun w _ => mul_nonneg (hpow m x w) (hpow n w z)) (Finset.mem_univ y)

private lemma exists_reaches_recurrent {Q : Matrix S S ℝ} (hQ : ∀ s t, 0 ≤ Q s t) (s : S) :
    ∃ r : S, Reaches Q s r ∧ IsRecurrentState Q r := by
  classical
  let reachSet (u : S) : Finset S := Finset.univ.filter fun v => Reaches Q u v
  have hne : (reachSet s).Nonempty := ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, reaches_refl Q s⟩⟩
  obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (reachSet s) (fun u => (reachSet u).card) hne
  have hsr : Reaches Q s r := (Finset.mem_filter.mp hr_mem).2
  refine ⟨r, hsr, fun u hru => ?_⟩
  have hsu : u ∈ reachSet s := Finset.mem_filter.mpr ⟨Finset.mem_univ u, reaches_trans hQ hsr hru⟩
  have hsub : reachSet u ⊆ reachSet r := fun v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, reaches_trans hQ hru (Finset.mem_filter.mp hv).2⟩
  have heq : reachSet u = reachSet r := Finset.eq_of_subset_of_card_le hsub (hr_min u hsu)
  have hrr : r ∈ reachSet r := Finset.mem_filter.mpr ⟨Finset.mem_univ r, reaches_refl Q r⟩
  rw [← heq] at hrr
  exact (Finset.mem_filter.mp hrr).2

private lemma add_submonoid_bezout {A : Set ℕ} (h0 : 0 ∈ A)
    (hadd : ∀ a b, a ∈ A → b ∈ A → a + b ∈ A) :
    ∀ F : Finset ℕ, (∀ x ∈ F, x ∈ A) →
      ∃ p q : ℕ, p ∈ A ∧ q ∈ A ∧ (p : ℤ) - (q : ℤ) = ((F.gcd (id : ℕ → ℕ) : ℕ) : ℤ) := by
  have hmul : ∀ (k x : ℕ), x ∈ A → k * x ∈ A := by
    intro k x hx
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.succ_mul]; exact hadd _ _ ih hx
  intro F
  induction F using Finset.induction with
  | empty =>
      intro _
      exact ⟨0, 0, h0, h0, by simp⟩
  | @insert x F' hxF ih =>
      intro hF
      have hx : x ∈ A := hF x (Finset.mem_insert_self x F')
      have hF' : ∀ y ∈ F', y ∈ A := fun y hy => hF y (Finset.mem_insert_of_mem hy)
      obtain ⟨p', q', hp', hq', hpq'⟩ := ih hF'
      set g : ℕ := F'.gcd (id : ℕ → ℕ)
      set a : ℤ := Nat.gcdA x g
      set b : ℤ := Nat.gcdB x g
      set ap : ℕ := a.toNat
      set am : ℕ := (-a).toNat
      set bp : ℕ := b.toNat
      set bm : ℕ := (-b).toNat
      have ha : (ap : ℤ) - (am : ℤ) = a := by
        dsimp [ap, am]; omega
      have hb : (bp : ℤ) - (bm : ℤ) = b := by
        dsimp [bp, bm]; omega
      refine ⟨ap * x + bp * p' + bm * q', am * x + bm * p' + bp * q', ?_, ?_, ?_⟩
      · exact hadd _ _ (hadd _ _ (hmul ap x hx) (hmul bp p' hp')) (hmul bm q' hq')
      · exact hadd _ _ (hadd _ _ (hmul am x hx) (hmul bm p' hp')) (hmul bp q' hq')
      · rw [Finset.gcd_insert, id_eq]
        have hg_eq : GCDMonoid.gcd x (F'.gcd (id : ℕ → ℕ)) = Nat.gcd x g := rfl
        have hbez : (Nat.gcd x g : ℤ) = (x : ℤ) * a + (g : ℤ) * b := Nat.gcd_eq_gcd_ab x g
        rw [hg_eq, hbez, ← hpq', ← ha, ← hb]
        push_cast
        ring

private lemma exists_pos_diag_eventually {Q : Matrix S S ℝ} (hQ : ∀ s t, 0 ≤ Q s t)
    {s0 : S} (haper : ∀ d : ℕ, (∀ n : ℕ, 1 ≤ n → 0 < (Q ^ n) s0 s0 → d ∣ n) → d = 1) :
    ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → 0 < (Q ^ n) s0 s0 := by
  classical
  let A : Set ℕ := {n | 0 < (Q ^ n) s0 s0}
  have h0 : 0 ∈ A := by simp [A, one_apply]
  have hpow : ∀ k a b, 0 ≤ (Q ^ k) a b := by
    intro k
    induction k with
    | zero => intro a b; simp only [pow_zero, one_apply]; split_ifs <;> norm_num
    | succ k ih =>
        intro a b; rw [pow_succ, mul_apply]
        exact Finset.sum_nonneg fun w _ => mul_nonneg (ih a w) (hQ w b)
  have hadd : ∀ a b, a ∈ A → b ∈ A → a + b ∈ A := by
    intro a b ha hb
    show 0 < (Q ^ (a + b)) s0 s0
    rw [pow_add, mul_apply]
    calc 0 < (Q ^ a) s0 s0 * (Q ^ b) s0 s0 := mul_pos ha hb
      _ ≤ ∑ w : S, (Q ^ a) s0 w * (Q ^ b) w s0 :=
          Finset.single_le_sum (fun w _ => mul_nonneg (hpow a s0 w) (hpow b w s0)) (Finset.mem_univ s0)
  have hmul : ∀ (k x : ℕ), x ∈ A → k * x ∈ A := by
    intro k x hx
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Nat.succ_mul]; exact hadd _ _ ih hx
  have hex1 : ∃ n : ℕ, 1 ≤ n ∧ n ∈ A := by
    by_contra hno
    push Not at hno
    have h2 : (2 : ℕ) = 1 := haper 2 fun n hn hpos => absurd hpos (not_lt.mpr (by
      exact (not_lt.mp (hno n hn))))
    omega
  let G (g : ℕ) : Prop :=
    ∃ F : Finset ℕ, F.Nonempty ∧ (∀ x ∈ F, 1 ≤ x ∧ x ∈ A) ∧ F.gcd (id : ℕ → ℕ) = g
  have hexG : ∃ g : ℕ, G g := by
    obtain ⟨n, hn1, hnA⟩ := hex1
    exact ⟨n, {n}, Finset.singleton_nonempty n, by simpa using ⟨hn1, hnA⟩, by simp⟩
  let g := Nat.find hexG
  have hg : G g := Nat.find_spec hexG
  obtain ⟨F, hFne, hFmem, hFgcd⟩ := hg
  have hg1 : g = 1 := by
    apply haper g
    intro n hn1 hnA
    have hG' : G (Nat.gcd n g) := by
      refine ⟨insert n F, Finset.insert_nonempty n F, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ⟨hn1, hnA⟩
        · exact hFmem x hxF
      · rw [Finset.gcd_insert, id_eq, hFgcd]; rfl
    have hle : g ≤ Nat.gcd n g := Nat.find_min' hexG hG'
    have hge : Nat.gcd n g ≤ g := Nat.gcd_le_right n (by
      by_contra h0g
      have hg0 : g = 0 := by omega
      rw [hg0] at hFgcd
      obtain ⟨x, hxF⟩ := hFne
      have hx0 : x = 0 := (Finset.gcd_eq_zero_iff.mp hFgcd) x hxF
      have hx1 : 1 ≤ x := (hFmem x hxF).1
      omega)
    have heq : Nat.gcd n g = g := le_antisymm hge hle
    rw [← heq]
    exact Nat.gcd_dvd_left n g
  obtain ⟨p, q, hp, hq, hpq⟩ := add_submonoid_bezout h0 hadd F (fun x hx => (hFmem x hx).2)
  rw [hFgcd, hg1] at hpq
  have hp_eq : p = q + 1 := by omega
  by_cases hq0 : q = 0
  · refine ⟨0, fun n _ => ?_⟩
    have h1A : 1 ∈ A := by rwa [hp_eq, hq0] at hp
    have hnA : n ∈ A := by simpa [mul_one] using hmul n 1 h1A
    exact hnA
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    refine ⟨q * q, fun n hn => ?_⟩
    set a := n / q
    set r := n % q
    have hr_lt : r < q := Nat.mod_lt n hqpos
    have hqa : q ≤ a := by
      have h1 : q * q ≤ n := hn
      exact (Nat.le_div_iff_mul_le hqpos).mpr h1
    have hdecomp : n = (a - r) * q + r * p := by
      have hdiv : q * a + r = n := Nat.div_add_mod n q
      rw [hp_eq]
      have hra : r ≤ a := le_trans hr_lt.le hqa
      zify [hra]
      have hdiv' : (q : ℤ) * a + r = n := by exact_mod_cast hdiv
      linarith
    rw [hdecomp]
    exact hadd _ _ (hmul (a - r) q hq) (hmul r p hp)

private lemma exists_pos_col [Nonempty S] {M : SingleArmMDP S} {y : S → Bool → ℝ}
    (hy0 : ∀ s a, 0 ≤ y s a) (hU : IsAperiodicUnichain (Ppi M y)) :
    ∃ (m : ℕ) (s0 : S) (ε : ℝ), 1 ≤ m ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ s : S, ε ≤ (Ppi M y ^ m) s s0 := by
  classical
  let P := Ppi M y
  have hP0 : ∀ s t, 0 ≤ P s t := Ppi_nonneg M hy0
  obtain ⟨s0, hs0_rec⟩ := hU.1
  have hall_reach : ∀ s : S, Reaches P s s0 := fun s => by
    obtain ⟨r, hsr, hr_rec⟩ := exists_reaches_recurrent hP0 s
    exact reaches_trans hP0 hsr (hU.2.1 r s0 hr_rec hs0_rec)
  obtain ⟨N0, hN0⟩ := exists_pos_diag_eventually hP0 (hU.2.2 s0 hs0_rec)
  choose ms hms using hall_reach
  let Mmax : ℕ := Finset.univ.sup ms
  let m : ℕ := Mmax + N0 + 1
  have hm1 : 1 ≤ m := by omega
  have hpos : ∀ s : S, 0 < (P ^ m) s s0 := by
    intro s
    have hle : ms s ≤ Mmax := Finset.le_sup (f := ms) (Finset.mem_univ s)
    have hge : N0 ≤ m - ms s := by omega
    have hdecomp : m = ms s + (m - ms s) := by omega
    rw [hdecomp, pow_add, mul_apply]
    calc 0 < (P ^ ms s) s s0 * (P ^ (m - ms s)) s0 s0 := mul_pos (hms s) (hN0 (m - ms s) hge)
      _ ≤ ∑ w : S, (P ^ ms s) s w * (P ^ (m - ms s)) w s0 :=
          Finset.single_le_sum
            (fun w _ => mul_nonneg (Ppi_pow_nonneg M hy0 (ms s) s w) (Ppi_pow_nonneg M hy0 (m - ms s) w s0))
            (Finset.mem_univ s0)
  obtain ⟨smin, _, hsmin⟩ := Finset.exists_min_image Finset.univ (fun s => (P ^ m) s s0) Finset.univ_nonempty
  refine ⟨m, s0, (P ^ m) smin s0, hm1, hpos smin, ?_, fun s => hsmin s (Finset.mem_univ s)⟩
  calc (P ^ m) smin s0
      ≤ ∑ t : S, (P ^ m) smin t :=
        Finset.single_le_sum (fun t _ => Ppi_pow_nonneg M hy0 m smin t) (Finset.mem_univ s0)
    _ = 1 := Ppi_pow_row_sum M y m smin

private lemma l1_contraction_step {Q : Matrix S S ℝ} {s0 : S} {ε : ℝ}
    (hQ0 : ∀ s t, 0 ≤ Q s t) (hQ1 : ∀ s, ∑ t, Q s t = 1)
    (hcol : ∀ s, ε ≤ Q s s0)
    {v : S → ℝ} (hv0 : ∑ s, v s = 0) :
    ∑ t, |(v ᵥ* Q) t| ≤ (1 - ε) * ∑ s, |v s| := by
  let R : Matrix S S ℝ := Matrix.of fun s t => Q s t - if t = s0 then ε else 0
  have hR0 : ∀ s t, 0 ≤ R s t := by
    intro s t
    simp only [R, of_apply]
    split_ifs with h
    · subst h; linarith [hcol s]
    · linarith [hQ0 s t]
  have hR1 : ∀ s, ∑ t, R s t = 1 - ε := by
    intro s
    simp only [R, of_apply, Finset.sum_sub_distrib, hQ1 s, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hvR : ∀ t, (v ᵥ* Q) t = ∑ s, v s * R s t := by
    intro t
    simp only [vecMul, dotProduct, R, of_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hv0, zero_mul, sub_zero]
  calc ∑ t, |(v ᵥ* Q) t|
      = ∑ t, |∑ s, v s * R s t| := Finset.sum_congr rfl fun t _ => by rw [hvR t]
    _ ≤ ∑ t, ∑ s, |v s * R s t| := Finset.sum_le_sum fun t _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t, ∑ s, |v s| * R s t := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [abs_mul, abs_of_nonneg (hR0 s t)]
    _ = ∑ s, |v s| * ∑ t, R s t := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    _ = ∑ s, |v s| * (1 - ε) := Finset.sum_congr rfl fun s _ => by rw [hR1 s]
    _ = (1 - ε) * ∑ s, |v s| := by rw [← Finset.sum_mul, mul_comm]

private lemma l1_sub_Xi_pow_le {M : SingleArmMDP S} {α : ℝ} {y : S → Bool → ℝ}
    (hF : LPFeasible M α y) {m : ℕ} {s0 : S} {ε : ℝ}
    (hm1 : 1 ≤ m) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcol : ∀ s, ε ≤ (Ppi M y ^ m) s s0) :
    ∀ {k : ℕ}, 1 ≤ k → ∀ s : S,
      ∑ t, |((Ppi M y - Xi y) ^ k) s t| ≤ 2 * (1 - ε) ^ ((k - 1) / m) := by
  have hy0 := hF.2.2.2
  have hbase : ∀ r : ℕ, 1 ≤ r → ∀ s : S, ∑ t, |((Ppi M y - Xi y) ^ r) s t| ≤ 2 := by
    intro r hr s
    rw [sub_Xi_pow hF hr]
    calc ∑ t, |(Ppi M y ^ r - Xi y) s t|
        ≤ ∑ t, (|(Ppi M y ^ r) s t| + |Xi y s t|) :=
          Finset.sum_le_sum fun t _ => abs_sub _ _
      _ = ∑ t, (Ppi M y ^ r) s t + ∑ t, muStar y t := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun t _ => abs_of_nonneg (Ppi_pow_nonneg M hy0 r s t)
          · exact Finset.sum_congr rfl fun t _ => by
              simp only [Xi, of_apply, abs_of_nonneg (muStar_nonneg hy0 t)]
      _ = 1 + 1 := by rw [Ppi_pow_row_sum, muStar_sum_one hF]
      _ = 2 := by norm_num
  have hstep : ∀ (j r : ℕ), 1 ≤ r → ∀ s : S,
      ∑ t, |((Ppi M y - Xi y) ^ (r + j * m)) s t| ≤ 2 * (1 - ε) ^ j := by
    intro j
    induction j with
    | zero =>
        intro r hr s
        simpa using hbase r hr s
    | succ j ih =>
        intro r hr s
        have hsum0 : ∑ u, ((Ppi M y - Xi y) ^ (r + j * m)) s u = 0 := by
          have h1 : 1 ≤ r + j * m := by omega
          rw [sub_Xi_pow hF h1]
          simp only [Matrix.sub_apply, Finset.sum_sub_distrib, Ppi_pow_row_sum, Xi, of_apply,
            muStar_sum_one hF, sub_self]
        have hrew : r + (j + 1) * m = (r + j * m) + m := by ring
        rw [hrew, sub_Xi_pow_add_eq_mul_Ppi_pow hF (by omega : 1 ≤ r + j * m) m]
        have hvec : ∀ t, (((Ppi M y - Xi y) ^ (r + j * m) * Ppi M y ^ m) s t) =
            ((fun u => ((Ppi M y - Xi y) ^ (r + j * m)) s u) ᵥ* (Ppi M y ^ m)) t := by
          intro t; rfl
        simp_rw [hvec]
        calc ∑ t, |((fun u => ((Ppi M y - Xi y) ^ (r + j * m)) s u) ᵥ* (Ppi M y ^ m)) t|
            ≤ (1 - ε) * ∑ u, |((Ppi M y - Xi y) ^ (r + j * m)) s u| :=
              l1_contraction_step (Ppi_pow_nonneg M hy0 m) (Ppi_pow_row_sum M y m) hcol hsum0
          _ ≤ (1 - ε) * (2 * (1 - ε) ^ j) :=
              mul_le_mul_of_nonneg_left (ih r hr s) (by linarith)
          _ = 2 * (1 - ε) ^ (j + 1) := by rw [pow_succ]; ring
  intro k hk s
  set j := (k - 1) / m
  set r := (k - 1) % m + 1
  have hkr : k = r + j * m := by
    have hdiv := Nat.div_add_mod (k - 1) m
    have h1 : m * j + (k - 1) % m = k - 1 := hdiv
    have h2 : j * m = m * j := Nat.mul_comm j m
    dsimp [r]
    omega
  rw [hkr]
  exact hstep j r (by omega) s

private lemma summable_rpow_div {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun k : ℕ => r ^ ((k - 1) / m)) := by
  by_cases hrz : r = 0
  · subst hrz
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) ?_
    intro k hk
    have hge : m + 1 ≤ k := by simpa [Finset.mem_range] using hk
    have hpos : 0 < (k - 1) / m := Nat.div_pos (by omega) (by omega)
    exact zero_pow (Nat.ne_of_gt hpos)
  · have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    set q : ℝ := r ^ (1 / (m : ℝ))
    have hq0 : 0 ≤ q := Real.rpow_nonneg hr0 _
    have hq1 : q < 1 := Real.rpow_lt_one hr0 hr1 (by positivity)
    have hgeom : Summable (fun k : ℕ => (r ^ (2 : ℝ))⁻¹ * q ^ k) :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    refine Summable.of_nonneg_of_le (fun k => pow_nonneg hr0 _) (fun k => ?_) hgeom
    have hdiv_ge : ((k : ℝ) / m) - 2 ≤ ((k - 1) / m : ℕ) := by
      have h1 : (k : ℕ) ≤ m * ((k - 1) / m) + (m - 1) + 1 := by
        have hdm := Nat.div_add_mod (k - 1) m
        have hlt := Nat.mod_lt (k - 1) (by omega : 0 < m)
        omega
      have h1r : (k : ℝ) ≤ (m : ℝ) * (((k - 1) / m : ℕ) : ℝ) + (m : ℝ) := by
        have : (k : ℕ) ≤ m * ((k - 1) / m) + m := by omega
        exact_mod_cast this
      rw [sub_le_iff_le_add]
      have h2 : (k : ℝ) / (m : ℝ) ≤ (((k - 1) / m : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hm_pos]
        linarith
      linarith
    calc r ^ ((k - 1) / m)
        = r ^ (((k - 1) / m : ℕ) : ℝ) := (Real.rpow_natCast r _).symm
      _ ≤ r ^ ((k : ℝ) / m - 2) :=
          Real.rpow_le_rpow_of_exponent_ge hrp hr1.le hdiv_ge
      _ = r ^ ((k : ℝ) / m) / r ^ (2 : ℝ) := Real.rpow_sub hrp _ _
      _ = (r ^ (2 : ℝ))⁻¹ * r ^ ((1 / (m : ℝ)) * (k : ℝ)) := by
          rw [div_eq_inv_mul]; congr 2; ring
      _ = (r ^ (2 : ℝ))⁻¹ * (r ^ (1 / (m : ℝ))) ^ (k : ℝ) := by
          rw [Real.rpow_mul hr0]
      _ = (r ^ (2 : ℝ))⁻¹ * q ^ k := by rw [Real.rpow_natCast]

end Helpers

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : SingleArmMDP S) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {y : S → Bool → ℝ} (hy : IsLPOptimal M α y) (hU : IsAperiodicUnichain (Ppi M y)) :
    Summable (fun k : ℕ => (Ppi M y - Xi y) ^ k * ((Ppi M y)ᵀ - (Xi y)ᵀ) ^ k) ∧
    (W M y).PosDef ∧
    ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u) := by
  have hF : LPFeasible M α y := hy.1
  have hy0 : ∀ s a, 0 ≤ y s a := hF.2.2.2
  set A : Matrix S S ℝ := Ppi M y - Xi y
  set T : ℕ → Matrix S S ℝ := fun k => A ^ k * ((Ppi M y)ᵀ - (Xi y)ᵀ) ^ k
  have hT_eq : ∀ k : ℕ, T k = A ^ k * (A ^ k)ᵀ := by
    intro k
    simp only [T, A, transpose_sub, transpose_pow]
  obtain ⟨m, s0, ε, hm1, hε0, hε1, hcol⟩ := exists_pos_col hy0 hU
  have hsum_entry : ∀ s t : S, Summable (fun k : ℕ => T k s t) := by
    intro s t
    have hdom : Summable (fun k : ℕ => if k = 0 then |T 0 s t| else 4 * ((1 - ε) ^ 2) ^ ((k - 1) / m)) := by
      have hmain : Summable (fun k : ℕ => 4 * ((1 - ε) ^ 2) ^ ((k - 1) / m)) :=
        (summable_rpow_div (sq_nonneg _) (by nlinarith) hm1).mul_left 4
      refine hmain.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_singleton 0).subset ?_
      intro k hk
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
      by_contra hne
      exact hk (if_neg hne).symm
    refine Summable.of_norm_bounded (g := fun k => if k = 0 then |T 0 s t| else 4 * ((1 - ε) ^ 2) ^ ((k - 1) / m)) hdom ?_
    intro k
    rw [Real.norm_eq_abs]
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [hT_eq k, mul_apply]
      calc |∑ u : S, (A ^ k) s u * (A ^ k)ᵀ u t|
          ≤ ∑ u : S, |(A ^ k) s u * (A ^ k) t u| := by
            simpa [transpose_apply] using Finset.abs_sum_le_sum_abs (fun u => (A ^ k) s u * (A ^ k)ᵀ u t) Finset.univ
        _ = ∑ u : S, |(A ^ k) s u| * |(A ^ k) t u| :=
            Finset.sum_congr rfl fun u _ => abs_mul _ _
        _ ≤ (∑ u : S, |(A ^ k) s u|) * (∑ v : S, |(A ^ k) t v|) := by
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun u _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun v => |(A ^ k) t v|)
                (fun v _ => abs_nonneg _) (Finset.mem_univ u)) (abs_nonneg _)
        _ ≤ (2 * (1 - ε) ^ ((k - 1) / m)) * (2 * (1 - ε) ^ ((k - 1) / m)) :=
            mul_le_mul (l1_sub_Xi_pow_le hF hm1 hε0 hε1 hcol hk1 s)
              (l1_sub_Xi_pow_le hF hm1 hε0 hε1 hcol hk1 t)
              (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = 4 * ((1 - ε) ^ ((k - 1) / m)) ^ 2 := by ring
        _ = 4 * ((1 - ε) ^ 2) ^ ((k - 1) / m) := by
            rw [← pow_mul, mul_comm _ 2, pow_mul]
  have hsum : Summable T := Pi.summable.mpr fun s => Pi.summable.mpr fun t => hsum_entry s t
  have hW_entry : ∀ s t : S, W M y s t = ∑' k : ℕ, T k s t := by
    intro s t
    let ev : Matrix S S ℝ →+ ℝ :=
      { toFun := fun M => M s t, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hev : Continuous ev := (continuous_apply t).comp (continuous_apply s)
    exact (hsum.hasSum.map ev hev).tsum_eq.symm
  have hT_symm : ∀ k s t, T k t s = T k s t := by
    intro k s t
    have h : (T k)ᵀ = T k := by
      rw [hT_eq k, transpose_mul, transpose_transpose]
    simpa [transpose_apply] using congr_fun (congr_fun h s) t
  have hW_herm : (W M y).IsHermitian := by
    ext s t
    simp only [conjTranspose_apply, star_trivial, hW_entry, hT_symm]
  have hquad : ∀ u : S → ℝ, u ⬝ᵥ u ≤ u ⬝ᵥ (W M y *ᵥ u) := by
    intro u
    have hsum_q : Summable (fun k : ℕ => u ⬝ᵥ (T k *ᵥ u)) := by
      have hterm : ∀ k, u ⬝ᵥ (T k *ᵥ u) = ∑ s, ∑ t, u s * (T k s t * u t) := by
        intro k; simp only [dotProduct, mulVec, Finset.mul_sum]
      simp_rw [hterm]
      exact summable_sum fun s _ => summable_sum fun t _ =>
        ((hsum_entry s t).mul_right (u t)).mul_left (u s)
    have hW_quad : u ⬝ᵥ (W M y *ᵥ u) = ∑' k : ℕ, u ⬝ᵥ (T k *ᵥ u) := by
      calc u ⬝ᵥ (W M y *ᵥ u)
          = ∑ s, ∑ t, u s * ((∑' k, T k s t) * u t) := by
              simp only [dotProduct, mulVec, Finset.mul_sum, hW_entry]
        _ = ∑ s, ∑ t, ∑' k, u s * (T k s t * u t) := by
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
              rw [← tsum_mul_right, ← tsum_mul_left]
        _ = ∑ s, ∑' k, ∑ t, u s * (T k s t * u t) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Summable.tsum_finsetSum fun t _ => ((hsum_entry s t).mul_right (u t)).mul_left (u s)]
        _ = ∑' k, ∑ s, ∑ t, u s * (T k s t * u t) := by
              rw [Summable.tsum_finsetSum fun s _ =>
                summable_sum fun t _ => ((hsum_entry s t).mul_right (u t)).mul_left (u s)]
        _ = ∑' k, u ⬝ᵥ (T k *ᵥ u) := by
              refine tsum_congr fun k => ?_
              simp only [dotProduct, mulVec, Finset.mul_sum]
    have hterm_nonneg : ∀ k : ℕ, 0 ≤ u ⬝ᵥ (T k *ᵥ u) := by
      intro k
      rw [hT_eq k]
      have hsq : u ⬝ᵥ ((A ^ k * (A ^ k)ᵀ) *ᵥ u) = ((A ^ k)ᵀ *ᵥ u) ⬝ᵥ ((A ^ k)ᵀ *ᵥ u) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      rw [hsq]
      exact Finset.sum_nonneg fun s _ => mul_self_nonneg _
    have h0_eq : u ⬝ᵥ (T 0 *ᵥ u) = u ⬝ᵥ u := by
      simp [T]
    rw [hW_quad, ← h0_eq]
    exact hsum_q.le_tsum 0 fun k _ => hterm_nonneg k
  have hW_posdef : (W M y).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hW_herm, fun u hu => ?_⟩
    simp only [star_trivial]
    have hpos_uu : 0 < u ⬝ᵥ u := by
      have hne : ∃ s, u s ≠ 0 := Function.ne_iff.mp hu
      obtain ⟨s, hs⟩ := hne
      calc 0 < u s * u s := mul_self_pos.mpr hs
        _ ≤ ∑ t, u t * u t :=
            Finset.single_le_sum (fun t _ => mul_self_nonneg (u t)) (Finset.mem_univ s)
    exact lt_of_lt_of_le hpos_uu (hquad u)
  exact ⟨hsum, hW_posdef, hquad⟩
