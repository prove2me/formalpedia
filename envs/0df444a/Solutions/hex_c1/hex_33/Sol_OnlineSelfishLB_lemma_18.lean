-- Prove2me | solution 1 for OnlineSelfishLB.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:06:11.933198+00:00
-- url     : https://prove2.me/submissions/cb01a2a0-1274-4a1d-96b3-2ffae34f4af2

import Mathlib
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

open OnlineSelfishLB

/-- A function whose increments are squeezed by the oscillation of an antitone function is
constant: if `|F t - F s| ≤ (t - s) (u s - u t)` for `0 < s ≤ t`, then `F t = F s`. -/
theorem lemma18_squeeze (F u : ℝ → ℝ)
    (h : ∀ s t : ℝ, 0 < s → s ≤ t → |F t - F s| ≤ (t - s) * (u s - u t))
    (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) : F t = F s := by
  have key : ∀ N : ℕ, 0 < N → |F t - F s| ≤ (t - s) / N * (u s - u t) := by
    intro N hN
    set x : ℕ → ℝ := fun k => s + k * ((t - s) / N) with hx
    have hx0 : x 0 = s := by simp [x]
    have hxN : x N = t := by
      simp only [x]; field_simp; ring
    have hstep : ∀ k, x (k + 1) - x k = (t - s) / N := by
      intro k; simp only [x]; push_cast; ring
    have hxpos : ∀ k, 0 < x k := by
      intro k; simp only [x]
      have : 0 ≤ (k : ℝ) * ((t - s) / N) := by
        apply mul_nonneg (Nat.cast_nonneg _)
        apply div_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    have hxle : ∀ k, x k ≤ x (k + 1) := by
      intro k; have := hstep k
      have : 0 ≤ (t - s) / N := div_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    have tele1 : F t - F s = ∑ k ∈ Finset.range N, (F (x (k + 1)) - F (x k)) := by
      rw [Finset.sum_range_sub (fun k => F (x k)), hx0, hxN]
    have tele2 : u s - u t = ∑ k ∈ Finset.range N, (u (x k) - u (x (k + 1))) := by
      rw [Finset.sum_range_sub' (fun k => u (x k)), hx0, hxN]
    rw [tele1]
    calc |∑ k ∈ Finset.range N, (F (x (k + 1)) - F (x k))|
        ≤ ∑ k ∈ Finset.range N, |F (x (k + 1)) - F (x k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, (t - s) / N * (u (x k) - u (x (k + 1))) := by
          apply Finset.sum_le_sum
          intro k _
          have := h (x k) (x (k + 1)) (hxpos k) (hxle k)
          rwa [hstep k] at this
      _ = (t - s) / N * (u s - u t) := by rw [← Finset.mul_sum, ← tele2]
  by_contra hne
  have hpos : 0 < |F t - F s| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set c := (t - s) * (u s - u t) with hc
  have hc0 : 0 ≤ c := by
    have := key 1 one_pos
    have h2 : |F t - F s| ≤ c := by simpa [c] using this
    linarith [abs_nonneg (F t - F s)]
  obtain ⟨N, hN⟩ := exists_nat_gt (c / |F t - F s|)
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg hc0 (abs_nonneg _)) hN
    exact_mod_cast this
  have := key N hNpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have e : (t - s) / N * (u s - u t) = c / N := by simp [c]; ring
  rw [e] at this
  rw [div_lt_iff₀ hpos] at hN
  rw [le_div_iff₀ hNr] at this
  nlinarith

/-- Positivity of a snoc'ed size vector. -/
theorem lemma18_snoc_pos {j : ℕ} (pre : Fin j → ℝ) (hpre : ∀ k, 0 < pre k) (p : ℝ)
    (hp : 0 < p) : ∀ k, 0 < (Fin.snoc pre p : Fin (j + 1) → ℝ) k := by
  intro k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [hp]
  · simp [hpre k]

/-- Under validity the unit time is nonnegative and bounded by `∑ 1/b_i` on positive sizes. -/
theorem lemma18_unitTime_bounds {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (j : ℕ) (pre : Fin j → ℝ) (hpre : ∀ k, 0 < pre k)
    (past : Fin j → Fin m) (t : ℝ) (ht : 0 < t) :
    0 ≤ unitTime A b j pre past t ∧ unitTime A b j pre past t ≤ ∑ i, 1 / b i := by
  obtain ⟨hnn, hsum⟩ := hA b hb j (Fin.snoc pre t) past (lemma18_snoc_pos pre hpre t ht)
  unfold unitTime
  constructor
  · exact Finset.sum_nonneg (fun i _ => div_nonneg (hnn i) (le_of_lt (hb i)))
  · apply Finset.sum_le_sum
    intro i _
    have hle : A.alloc b j (Fin.snoc pre t) past i ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
    rw [div_eq_mul_one_div]
    have : 0 ≤ 1 / b i := le_of_lt (one_div_pos.mpr (hb i))
    nlinarith

/-- An antitone function on `(0, ∞)` that is bounded by `M` there is interval integrable on
`[a, c]` for `0 ≤ a, c`. -/
theorem lemma18_intervalIntegrable (u : ℝ → ℝ) (M : ℝ) (hanti : AntitoneOn u (Set.Ioi 0))
    (hM : ∀ t, 0 < t → u t ≤ M) (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    IntervalIntegrable u MeasureTheory.volume a c := by
  set v : ℝ → ℝ := fun t => if 0 < t then u t else M with hv
  have hvanti : AntitoneOn v (Set.Ici 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ici] at hx hy
    simp only [v]
    by_cases hx0 : 0 < x
    · have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
      simp [hx0, hy0]
      exact hanti hx0 hy0 hxy
    · by_cases hy0 : 0 < y
      · simp [hx0, hy0]; exact hM y hy0
      · simp [hx0, hy0]
  have hvi : IntervalIntegrable v MeasureTheory.volume a c := by
    apply AntitoneOn.intervalIntegrable
    apply hvanti.mono
    intro x hx
    rcases Set.mem_uIcc.mp hx with h | h
    · exact le_trans ha h.1
    · exact le_trans hc h.1
  have heq : ∀ x ∈ Set.uIoc a c, v x = u x := by
    intro x hx
    have hx0 : 0 < x := by
      rcases Set.mem_uIoc.mp hx with h | h
      · exact lt_of_le_of_lt ha h.1
      · exact lt_of_le_of_lt hc h.1
    simp [v, hx0]
  rw [intervalIntegrable_iff] at hvi ⊢
  exact hvi.congr_fun heq measurableSet_uIoc

theorem solution {m : ℕ} (A : OnlineAlg m) (hA : IsValid A) (fee : JobFee m) :
    JobTruthful A fee ↔
      JobMonotone A ∧
        ∀ b : Fin m → ℝ, (∀ i, 0 < b i) → ∀ (j : ℕ) (pre : Fin j → ℝ), (∀ k, 0 < pre k) →
          ∀ past : Fin j → Fin m, ∃ Q0 : ℝ, ∀ p : ℝ, 0 < p →
            fee b j (Fin.snoc pre p) past =
              Q0 - (∑ i, (curCompletion b pre past i *
                    (A.alloc b j (Fin.snoc pre p) past i - A.alloc b j (Fin.snoc pre 0) past i) +
                  1 / b i * (p * A.alloc b j (Fin.snoc pre p) past i))) +
                ∫ t in (0 : ℝ)..p, unitTime A b j pre past t := by
  -- notation for a fixed state
  have cost_eq : ∀ b : Fin m → ℝ, ∀ (j : ℕ) (pre : Fin j → ℝ) (past : Fin j → Fin m) (t p : ℝ),
      jobCost A fee b j pre past t p =
        (fee b j (Fin.snoc pre p) past +
          ∑ i, A.alloc b j (Fin.snoc pre p) past i * curCompletion b pre past i) +
          t * unitTime A b j pre past p := by
    intro b j pre past t p
    unfold jobCost unitTime
    rw [Finset.mul_sum]
    have : ∀ i, A.alloc b j (Fin.snoc pre p) past i * (curCompletion b pre past i + t / b i) =
        A.alloc b j (Fin.snoc pre p) past i * curCompletion b pre past i +
          t * (A.alloc b j (Fin.snoc pre p) past i / b i) := by intro i; ring
    simp_rw [this, Finset.sum_add_distrib]
    ring
  constructor
  · intro htr
    -- monotonicity
    have hmono : JobMonotone A := by
      intro b hb j pre hpre past p p' hp hpp'
      have hp' : 0 < p' := lt_of_lt_of_le hp hpp'
      have h1 := htr b hb j pre hpre past p p' hp hp'
      have h2 := htr b hb j pre hpre past p' p hp' hp
      rw [cost_eq, cost_eq] at h1 h2
      rcases eq_or_lt_of_le hpp' with heq | hlt
      · subst heq; exact le_refl _
      · have : (p' - p) * (unitTime A b j pre past p' - unitTime A b j pre past p) ≤ 0 := by
          nlinarith
        have hpos : 0 < p' - p := by linarith
        by_contra hcon
        push Not at hcon
        have : 0 < (p' - p) * (unitTime A b j pre past p' - unitTime A b j pre past p) :=
          mul_pos hpos (by linarith)
        linarith
    refine ⟨hmono, ?_⟩
    intro b hb j pre hpre past
    set u : ℝ → ℝ := fun t => unitTime A b j pre past t with hu
    set R : ℝ → ℝ := fun p => fee b j (Fin.snoc pre p) past +
      ∑ i, A.alloc b j (Fin.snoc pre p) past i * curCompletion b pre past i with hR
    have hanti : AntitoneOn u (Set.Ioi 0) := by
      intro x hx y hy hxy
      exact hmono b hb j pre hpre past x y hx hxy
    have hM : ∀ t, 0 < t → u t ≤ ∑ i, 1 / b i := fun t ht =>
      (lemma18_unitTime_bounds A hA b hb j pre hpre past t ht).2
    have hint : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → IntervalIntegrable u MeasureTheory.volume a c :=
      fun a c ha hc => lemma18_intervalIntegrable u _ hanti hM a c ha hc
    -- the envelope `V(p) = R p + p u p`
    set F : ℝ → ℝ := fun p => R p + p * u p - ∫ t in (0 : ℝ)..p, u t with hF
    have hIC : ∀ s t : ℝ, 0 < s → 0 < t → R t + t * u t ≤ R s + t * u s := by
      intro s t hs ht
      have := htr b hb j pre hpre past t s ht hs
      rw [cost_eq, cost_eq] at this
      simpa [R, u] using this
    have hsq : ∀ s t : ℝ, 0 < s → s ≤ t → |F t - F s| ≤ (t - s) * (u s - u t) := by
      intro s t hs hst
      have ht : 0 < t := lt_of_lt_of_le hs hst
      have hsplit : (∫ x in (0 : ℝ)..t, u x) - (∫ x in (0 : ℝ)..s, u x) = ∫ x in s..t, u x :=
        intervalIntegral.integral_interval_sub_left (hint 0 t le_rfl ht.le)
          (hint 0 s le_rfl hs.le)
      have hlo : (t - s) * u t ≤ ∫ x in s..t, u x := by
        have : ∫ x in s..t, u t ≤ ∫ x in s..t, u x := by
          apply intervalIntegral.integral_mono_on hst intervalIntegrable_const
            (hint s t hs.le ht.le)
          intro x hx
          exact hanti (lt_of_lt_of_le hs hx.1) ht hx.2
        simpa [intervalIntegral.integral_const, smul_eq_mul] using this
      have hhi : ∫ x in s..t, u x ≤ (t - s) * u s := by
        have : ∫ x in s..t, u x ≤ ∫ x in s..t, u s := by
          apply intervalIntegral.integral_mono_on hst (hint s t hs.le ht.le)
            intervalIntegrable_const
          intro x hx
          exact hanti hs (lt_of_lt_of_le hs hx.1) hx.1
        simpa [intervalIntegral.integral_const, smul_eq_mul] using this
      have h1 := hIC s t hs ht
      have h2 := hIC t s ht hs
      have e : F t - F s = (R t + t * u t) - (R s + s * u s) - ∫ x in s..t, u x := by
        simp only [F]; rw [← hsplit]; ring
      rw [e, abs_le]
      constructor <;> nlinarith
    have hconst : ∀ p, 0 < p → F p = F 1 := by
      intro p hp
      rcases le_total 1 p with h | h
      · exact lemma18_squeeze F u hsq 1 p one_pos h
      · exact (lemma18_squeeze F u hsq p 1 hp h).symm
    refine ⟨F 1 - ∑ i, curCompletion b pre past i * A.alloc b j (Fin.snoc pre 0) past i, ?_⟩
    intro p hp
    have hFp := hconst p hp
    have hFpdef : F p = (fee b j (Fin.snoc pre p) past +
        ∑ i, A.alloc b j (Fin.snoc pre p) past i * curCompletion b pre past i) + p * u p -
        ∫ t in (0 : ℝ)..p, u t := rfl
    have hup : u p = ∑ i, A.alloc b j (Fin.snoc pre p) past i / b i := rfl
    have e1 : ∑ i, (curCompletion b pre past i *
          (A.alloc b j (Fin.snoc pre p) past i - A.alloc b j (Fin.snoc pre 0) past i) +
        1 / b i * (p * A.alloc b j (Fin.snoc pre p) past i)) =
        ∑ i, A.alloc b j (Fin.snoc pre p) past i * curCompletion b pre past i
          - ∑ i, curCompletion b pre past i * A.alloc b j (Fin.snoc pre 0) past i
          + p * ∑ i, A.alloc b j (Fin.snoc pre p) past i / b i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [e1]
    rw [hup] at hFpdef
    linarith
  · rintro ⟨hmono, hfee⟩
    intro b hb j pre hpre past t p ht hp
    obtain ⟨Q0, hQ⟩ := hfee b hb j pre hpre past
    set u : ℝ → ℝ := fun t => unitTime A b j pre past t with hu
    have hanti : AntitoneOn u (Set.Ioi 0) := by
      intro x hx y hy hxy
      exact hmono b hb j pre hpre past x y hx hxy
    have hM : ∀ t, 0 < t → u t ≤ ∑ i, 1 / b i := fun t ht =>
      (lemma18_unitTime_bounds A hA b hb j pre hpre past t ht).2
    have hint : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c → IntervalIntegrable u MeasureTheory.volume a c :=
      fun a c ha hc => lemma18_intervalIntegrable u _ hanti hM a c ha hc
    -- the cost of reporting `r` is a constant plus `∫_0^r u + (t - r) u(r)`
    have hcost : ∀ r, 0 < r → jobCost A fee b j pre past t r =
        (Q0 + ∑ i, curCompletion b pre past i * A.alloc b j (Fin.snoc pre 0) past i) +
          ((∫ x in (0 : ℝ)..r, u x) + (t - r) * u r) := by
      intro r hr
      rw [cost_eq, hQ r hr]
      have e1 : ∑ i, (curCompletion b pre past i *
            (A.alloc b j (Fin.snoc pre r) past i - A.alloc b j (Fin.snoc pre 0) past i) +
          1 / b i * (r * A.alloc b j (Fin.snoc pre r) past i)) =
          ∑ i, A.alloc b j (Fin.snoc pre r) past i * curCompletion b pre past i
            - ∑ i, curCompletion b pre past i * A.alloc b j (Fin.snoc pre 0) past i
            + r * ∑ i, A.alloc b j (Fin.snoc pre r) past i / b i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [e1]
      simp only [u, unitTime]
      ring
    rw [hcost t ht, hcost p hp]
    have hsplit : (∫ x in (0 : ℝ)..t, u x) - (∫ x in (0 : ℝ)..p, u x) = ∫ x in p..t, u x :=
      intervalIntegral.integral_interval_sub_left (hint 0 t le_rfl ht.le) (hint 0 p le_rfl hp.le)
    suffices h : ∫ x in p..t, u x ≤ (t - p) * u p by simp only [sub_self, zero_mul]; linarith
    rcases le_total p t with hpt | hpt
    · have : ∫ x in p..t, u x ≤ ∫ x in p..t, u p := by
        apply intervalIntegral.integral_mono_on hpt (hint p t hp.le ht.le) intervalIntegrable_const
        intro x hx
        exact hanti hp (lt_of_lt_of_le hp hx.1) hx.1
      simpa [intervalIntegral.integral_const, smul_eq_mul] using this
    · have : ∫ x in t..p, u p ≤ ∫ x in t..p, u x := by
        apply intervalIntegral.integral_mono_on hpt intervalIntegrable_const (hint t p ht.le hp.le)
        intro x hx
        exact hanti (lt_of_lt_of_le ht hx.1) hp hx.2
      rw [intervalIntegral.integral_symm]
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
