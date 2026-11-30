-- Prove2me | solution 1 for LefebvreVariations.rate_monotonic_harmonic_three_tasks
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:30:37.829167+00:00
-- url     : https://prove2.me/submissions/bf568e96-15b9-4525-a0f7-255be38fa7b0

import Mathlib

/-!
Informal proof. Write `S i t` for the slots before `t` given to task `i`. Since `T 0 ∣ T 1 ∣ T 2`,
the periods are nondecreasing, so the priority order is the index order, and `T j ∣ T i` for
`j ≤ i`. Utilization `≤ 1` gives `∑_{j<i} (T i / T j) C j + C i ≤ T i` for each `i`.

* Upper bound: task `j` runs only while it has pending work, so `S j (m T j) ≤ m C j`.
* Busy window: if task `i` is pending in every slot of `[a, b)`, some task `j ≤ i` runs in each
  of them, so `∑_{j ≤ i} S j` grows by at least `b - a`.
* Strong induction on `i`, then induction on `m`: suppose `S i ((m+1) T i) < (m+1) C i`. Then
  task `i` is pending throughout `[m T i, (m+1) T i)`. Tasks `j < i` get at most `(T i / T j) C j`
  slots in that window (lower bound at `m T i` from the induction on `i`, upper bound above), and
  task `i` gets fewer than `C i`. So the window has fewer than `T i` busy slots: contradiction.
-/

section RMH

variable {n : ℕ} (C T : Fin n → ℕ) (σ : ℕ → Option (Fin n))

/-- Slots before `t` given to task `i`. -/
def rmhS (i : Fin n) (t : ℕ) : ℕ := ((Finset.range t).filter (fun s => σ s = some i)).card

theorem rmhS_succ (i : Fin n) (t : ℕ) :
    rmhS σ i (t + 1) = rmhS σ i t + if σ t = some i then 1 else 0 := by
  unfold rmhS
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem rmhS_mono (i : Fin n) {a b : ℕ} (h : a ≤ b) : rmhS σ i a ≤ rmhS σ i b := by
  apply Finset.card_le_card
  intro x
  simp only [Finset.mem_filter, Finset.mem_range]
  exact fun hx => ⟨by omega, hx.2⟩

theorem rmh_rel (t T : ℕ) (hT : 1 ≤ T) :
    ((Finset.range (t + 1)).filter (fun k => k * T ≤ t)).card = t / T + 1 := by
  have : (Finset.range (t + 1)).filter (fun k => k * T ≤ t) = Finset.range (t / T + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    simp only [Nat.lt_succ_iff]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      nlinarith
  rw [this, Finset.card_range]

/-- General harmonic rate-monotonic theorem, tasks ordered by index. -/
theorem rmh_general (hT : ∀ i, 1 ≤ T i) (hdvd : ∀ j i, j ≤ i → T j ∣ T i)
    (hU : ∀ i, (∑ j ∈ Finset.univ.filter (· < i), (T i / T j) * C j) + C i ≤ T i)
    (hσ : ∀ t i, σ t = some i ↔ rmhS σ i t < C i * (t / T i + 1) ∧
      ∀ j, j < i → C j * (t / T j + 1) ≤ rmhS σ j t)
    (i : Fin n) (m : ℕ) : m * C i ≤ rmhS σ i (m * T i) := by
  -- upper bound
  have hup : ∀ j t, rmhS σ j t ≤ C j * ((t + T j - 1) / T j) := by
    intro j t
    induction t with
    | zero => simp [rmhS]
    | succ t ih =>
      rw [rmhS_succ]
      have hTj := hT j
      have e : (t + 1 + T j - 1) / T j = t / T j + 1 := by
        rw [show t + 1 + T j - 1 = t + 1 * T j by omega, Nat.add_mul_div_right _ _ (by omega)]
      rw [e]
      split_ifs with h
      · have := ((hσ t j).1 h).1
        omega
      · have : (t + T j - 1) / T j ≤ t / T j + 1 := by
          rw [← Nat.add_div_right t (show 0 < T j by omega)]
          exact Nat.div_le_div_right (by omega)
        have := Nat.mul_le_mul_left (C j) this
        omega
  have hupm : ∀ j m, rmhS σ j (m * T j) ≤ m * C j := by
    intro j m
    have h := hup j (m * T j)
    have hTj := hT j
    have e : (m * T j + T j - 1) / T j = m := by
      rw [show m * T j + T j - 1 = (T j - 1) + m * T j by omega,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      simp
    rw [e] at h
    linarith [Nat.mul_comm m (C j)]
  -- a pending task forces some task of index ≤ i to run
  have hrun : ∀ t i, rmhS σ i t < C i * (t / T i + 1) → ∃ j, j ≤ i ∧ σ t = some j := by
    intro t i hp
    classical
    set P := Finset.univ.filter (fun j => j ≤ i ∧ rmhS σ j t < C j * (t / T j + 1)) with hP
    have hne : P.Nonempty := ⟨i, by simp [hP, hp]⟩
    set j := P.min' hne
    have hjP : j ∈ P := Finset.min'_mem P hne
    simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and] at hjP
    refine ⟨j, hjP.1, (hσ t j).2 ⟨hjP.2, ?_⟩⟩
    intro j' hj'
    by_contra hc
    have : j' ∈ P := by
      simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_trans hj'.le hjP.1, by omega⟩
    have := Finset.min'_le P j' this
    exact absurd hj' (not_lt.2 this)
  -- busy window
  have hwin : ∀ i a d, (∀ t, a ≤ t → t < a + d → ∃ j, j ≤ i ∧ σ t = some j) →
      rmhS σ i a + (∑ j ∈ Finset.univ.filter (· < i), rmhS σ j a) + d ≤
        rmhS σ i (a + d) + ∑ j ∈ Finset.univ.filter (· < i), rmhS σ j (a + d) := by
    intro i a d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro h
      have ih' := ih (fun t h1 h2 => h t h1 (by omega))
      obtain ⟨j0, hj0, hs⟩ := h (a + d) (by omega) (by omega)
      rw [show a + (d + 1) = a + d + 1 by omega, rmhS_succ]
      simp only [rmhS_succ, Finset.sum_add_distrib]
      rcases lt_or_eq_of_le hj0 with hlt | heq
      · have : 1 ≤ ∑ j ∈ Finset.univ.filter (· < i), if σ (a + d) = some j then 1 else 0 := by
          have := Finset.single_le_sum (f := fun j => if σ (a + d) = some j then 1 else 0)
            (fun _ _ => Nat.zero_le _) (show j0 ∈ Finset.univ.filter (· < i) by simp [hlt])
          simpa [hs] using this
        omega
      · subst heq
        simp only [hs, if_true]
        omega
  -- main induction
  have key : ∀ v, ∀ i : Fin n, i.val = v → ∀ m, m * C i ≤ rmhS σ i (m * T i) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v IHv =>
    intro i hiv m
    have IH : ∀ j, j < i → ∀ m, m * C j ≤ rmhS σ j (m * T j) :=
      fun j hj => IHv j.val (by rw [← hiv]; exact hj) j rfl
    induction m with
    | zero => simp
    | succ m ihm =>
      by_contra hcon
      replace hcon := Nat.lt_of_not_le hcon
      have hTi := hT i
      set a := m * T i with ha
      have hb : (m + 1) * T i = a + T i := by rw [ha]; ring
      rw [hb] at hcon
      have hbusy : ∀ t, a ≤ t → t < a + T i → ∃ j, j ≤ i ∧ σ t = some j := by
        intro t h1 h2
        apply hrun t i
        have hdiv : t / T i = m := by
          apply Nat.div_eq_of_lt_le
          · rw [ha] at h1; linarith
          · rw [ha] at h2; linarith
        have := rmhS_mono σ i (show t ≤ a + T i by omega)
        rw [hdiv]; nlinarith
      have hw := hwin i a (T i) hbusy
      set X := ∑ j ∈ Finset.univ.filter (· < i), (T i / T j) * C j with hX
      have hRa : m * X ≤ ∑ j ∈ Finset.univ.filter (· < i), rmhS σ j a := by
        rw [hX, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have e : a = (m * (T i / T j)) * T j := by
          rw [ha, Nat.mul_assoc, Nat.div_mul_cancel (hdvd j i hj.le)]
        rw [e]
        have := IH j hj (m * (T i / T j))
        linarith [Nat.mul_assoc m (T i / T j) (C j)]
      have hRb : ∑ j ∈ Finset.univ.filter (· < i), rmhS σ j (a + T i) ≤ m * X + X := by
        rw [hX, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have e : a + T i = ((m + 1) * (T i / T j)) * T j := by
          rw [Nat.mul_assoc, Nat.div_mul_cancel (hdvd j i hj.le), ha]; ring
        rw [e]
        have := hupm j ((m + 1) * (T i / T j))
        nlinarith
      have hUi := hU i
      rw [← hX] at hUi
      have hmc : (m + 1) * C i = m * C i + C i := by ring
      omega
  exact key i.val i rfl m

end RMH

theorem solution (C T : Fin 3 → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i) (hdvd₁ : T 0 ∣ T 1) (hdvd₂ : T 1 ∣ T 2)
    (hU : ∑ i, (C i : ℝ) / (T i : ℝ) ≤ 1)
    (σ : ℕ → Option (Fin 3))
    (hσ : ∀ (t : ℕ) (i : Fin 3), σ t = some i ↔
      (((Finset.range t).filter (fun s => σ s = some i)).card <
          C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card) ∧
      ∀ j : Fin 3, (T j < T i ∨ (T j = T i ∧ j < i)) →
        C j * ((Finset.range (t + 1)).filter (fun k => k * T j ≤ t)).card ≤
          ((Finset.range t).filter (fun s => σ s = some j)).card)
    (i : Fin 3) (k : ℕ) :
    (k + 1) * C i ≤
      ((Finset.range ((k + 1) * T i)).filter (fun s => σ s = some i)).card := by
  have hT : ∀ i, 1 ≤ T i := fun i => le_trans (hC i) (hCT i)
  obtain ⟨a, ha⟩ := hdvd₁
  obtain ⟨b, hb⟩ := hdvd₂
  have hT0 := hT 0
  have hT1 := hT 1
  have hT2 := hT 2
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at ha; omega
    · exact h
  have hb1 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hb; omega
    · exact h
  have h01 : T 0 ≤ T 1 := by rw [ha]; nlinarith
  have h12 : T 1 ≤ T 2 := by rw [hb]; nlinarith
  have hdvd : ∀ j i : Fin 3, j ≤ i → T j ∣ T i := by
    intro j i hji
    have d01 : T 0 ∣ T 1 := ⟨a, ha⟩
    have d12 : T 1 ∣ T 2 := ⟨b, hb⟩
    fin_cases i <;> fin_cases j <;> first | exact dvd_refl _ | exact d01 | exact d12 | exact dvd_trans d01 d12 | exact absurd hji (by decide)
  have hprio : ∀ j i : Fin 3, (T j < T i ∨ (T j = T i ∧ j < i)) ↔ j < i := by
    intro j i
    fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] <;> omega
  -- utilization as integers
  have hq1 : T 1 / T 0 = a := by rw [ha]; exact Nat.mul_div_cancel_left a (by omega)
  have hq2 : T 2 / T 1 = b := by rw [hb]; exact Nat.mul_div_cancel_left b (by omega)
  have hq02 : T 2 / T 0 = a * b := by
    rw [hb, ha, Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
  have hUr : (C 0 : ℝ) / T 0 + C 1 / T 1 + C 2 / T 2 ≤ 1 := by
    simpa [Fin.sum_univ_three] using hU
  have hT0r : (0 : ℝ) < T 0 := by exact_mod_cast hT0
  have hT1r : (0 : ℝ) < T 1 := by exact_mod_cast hT1
  have hT2r : (0 : ℝ) < T 2 := by exact_mod_cast hT2
  have hU2 : C 0 * (a * b) + C 1 * b + C 2 ≤ T 2 := by
    have e1 : (C 0 : ℝ) / T 0 = C 0 * (a * b) / T 2 := by
      rw [hb, ha]; push_cast; field_simp
    have e2 : (C 1 : ℝ) / T 1 = C 1 * b / T 2 := by
      rw [hb]; push_cast; field_simp
    rw [e1, e2, ← add_div, ← add_div, div_le_one hT2r] at hUr
    exact_mod_cast hUr
  have hU1 : C 0 * a + C 1 ≤ T 1 := by
    have hc2 : (0 : ℝ) ≤ C 2 / T 2 := by positivity
    have h' : (C 0 : ℝ) / T 0 + C 1 / T 1 ≤ 1 := by linarith
    have e1 : (C 0 : ℝ) / T 0 = C 0 * a / T 1 := by
      rw [ha]; push_cast; field_simp
    rw [e1, ← add_div, div_le_one hT1r] at h'
    exact_mod_cast h'
  have hUn : ∀ i : Fin 3,
      (∑ j ∈ Finset.univ.filter (· < i), (T i / T j) * C j) + C i ≤ T i := by
    intro i
    fin_cases i
    · simpa using hCT 0
    · have e : Finset.univ.filter (· < (1 : Fin 3)) = {0} := by decide
      simp only [Fin.mk_one, e, Finset.sum_singleton, hq1]
      linarith [Nat.mul_comm a (C 0)]
    · have e : Finset.univ.filter (· < (2 : Fin 3)) = {0, 1} := by decide
      simp only [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, e]
      rw [Finset.sum_pair (by decide), hq02, hq2]
      linarith [Nat.mul_comm (a * b) (C 0), Nat.mul_comm b (C 1)]
  have hσ' : ∀ t i, σ t = some i ↔ rmhS σ i t < C i * (t / T i + 1) ∧
      ∀ j, j < i → C j * (t / T j + 1) ≤ rmhS σ j t := by
    intro t i
    rw [hσ t i, rmh_rel t _ (hT i)]
    unfold rmhS
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      have := h2 j ((hprio j i).2 hj)
      rwa [rmh_rel t _ (hT j)] at this
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun j hj => ?_⟩
      rw [rmh_rel t _ (hT j)]
      exact h2 j ((hprio j i).1 hj)
  exact rmh_general C T σ hT hdvd hUn hσ' i (k + 1)
