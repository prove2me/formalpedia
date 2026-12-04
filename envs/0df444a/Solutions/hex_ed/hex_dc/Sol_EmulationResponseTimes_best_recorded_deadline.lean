-- Prove2me | solution 1 for EmulationResponseTimes.best_recorded_deadline
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-04T13:52:51.077712+00:00
-- url     : https://prove2.me/submissions/f2212cd6-4ab6-4fcc-aeb0-b3b818f2b6c7

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open scoped BigOperators

set_option maxHeartbeats 1000000

theorem solution (n : Nat) (cut : Fin (n + 1) → ℝ)
    (hzero : cut 0 = 0) (horder : Monotone cut)
    (slow fast : ℝ) (hs : 0 ≤ slow) (hf : slow ≤ fast) :
    let mass (r : ℝ) (i : Fin (n + 1)) : ℝ :=
      Fin.lastCases (motive := fun _ => ℝ) (Real.exp (-r * cut (Fin.last n)))
        (fun j : Fin n => Real.exp (-r * cut j.castSucc) - Real.exp (-r * cut j.succ)) i
    let gap (t : ℝ) := Real.exp (-slow * t) - Real.exp (-fast * t)
    ∃ k : Fin (n + 1),
      (∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j < k),
          (mass fast i - mass slow i)) = gap (cut k) ∧
      ∀ event : Finset (Fin (n + 1)),
        |∑ i ∈ event, (mass fast i - mass slow i)| ≤ gap (cut k) := by
  dsimp only
  let mass : ℝ → Fin (n + 1) → ℝ := fun r i =>
    Fin.lastCases (motive := fun _ => ℝ) (Real.exp (-r * cut (Fin.last n)))
      (fun j : Fin n => Real.exp (-r * cut j.castSucc) - Real.exp (-r * cut j.succ)) i
  let gap : ℝ → ℝ := fun t => Real.exp (-slow * t) - Real.exp (-fast * t)
  let S : Fin (n + 1) → ℝ := fun i => gap (cut i)
  let T : ℕ → ℝ := fun j => if h : j ≤ n then S ⟨j, Nat.lt_succ_of_le h⟩ else 0
  let w : Fin (n + 1) → ℝ := fun i => mass fast i - mass slow i
  change ∃ k : Fin (n + 1),
      (∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j < k), w i) = gap (cut k) ∧
      ∀ event : Finset (Fin (n + 1)), |∑ i ∈ event, w i| ≤ gap (cut k)
  -- nonnegativity of the gap on the (nonnegative) cut points
  have hcut_nonneg : ∀ i : Fin (n + 1), 0 ≤ cut i := by
    intro i
    have h0i : (0 : Fin (n + 1)) ≤ i := Fin.le_def.mpr (Nat.zero_le _)
    have h := horder h0i
    simpa [hzero] using h
  have hS_nonneg : ∀ i : Fin (n + 1), 0 ≤ S i := by
    intro i
    have h1 : -fast * cut i ≤ -slow * cut i := by nlinarith [hcut_nonneg i, hf]
    have h2 : Real.exp (-fast * cut i) ≤ Real.exp (-slow * cut i) := Real.exp_le_exp.mpr h1
    simp only [S, gap]
    linarith
  -- basic properties of the auxiliary sequence T
  have hT_eq : ∀ j (hj : j ≤ n), T j = S ⟨j, Nat.lt_succ_of_le hj⟩ := by
    intro j hj
    simp [T, hj]
  have hT_last : T (n + 1) = 0 := by
    have h : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
    simp [T, h]
  have hT_zero : T 0 = 0 := by
    simp [T, S, gap, hzero]
  -- the mass differences are increments of T
  have hwT : ∀ i : Fin (n + 1), w i = T (i.val + 1) - T i.val := by
    intro i
    refine Fin.lastCases (motive := fun i => w i = T (i.val + 1) - T i.val) ?_ ?_ i
    · have hlast : (Fin.last n).val = n := Fin.val_last n
      have hTn : T n = S (Fin.last n) := by
        rw [hT_eq n le_rfl]
        exact congrArg S (Fin.ext rfl)
      simp only [w, mass, Fin.lastCases_last, hlast, hTn, hT_last, S, gap]
      ring
    · intro j
      have hj : j.val + 1 ≤ n := Nat.succ_le_of_lt j.isLt
      have hTj : T j.val = S j.castSucc := by
        rw [hT_eq j.val (le_of_lt j.isLt)]
        exact congrArg S (Fin.ext rfl)
      have hTj1 : T (j.val + 1) = S j.succ := by
        rw [hT_eq (j.val + 1) hj]
        exact congrArg S (Fin.ext rfl)
      simp only [w, mass, Fin.lastCases_castSucc, hTj, hTj1, S, gap,
        Fin.val_castSucc]
      ring
  -- prefix sums telescope
  have hpref : ∀ k : Fin (n + 1),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), w i) = S k := by
    intro k
    have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), w i)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k),
            (T (i.val + 1) - T i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hwT i
    rw [h1, Finset.sum_filter]
    simp only [Fin.lt_def]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < k.val then T (j + 1) - T j else 0) (n + 1)]
    have hfilter : (∑ j ∈ Finset.range (n + 1),
          (if j < k.val then T (j + 1) - T j else 0))
        = ∑ j ∈ Finset.range k.val, (T (j + 1) - T j) := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hj⟩
        exact hj
      · intro hj
        exact ⟨lt_trans hj k.isLt, hj⟩
    rw [hfilter, Finset.sum_range_sub T k.val, hT_eq k.val (Nat.le_of_lt_succ k.isLt)]
    have hfin : (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt)⟩ : Fin (n + 1)) = k :=
      Fin.ext rfl
    rw [hfin, hT_zero]
    ring
  -- the full sum vanishes
  have htotal : (∑ i : Fin (n + 1), w i) = 0 := by
    have h1 : (∑ i : Fin (n + 1), w i)
        = ∑ i : Fin (n + 1), (T (i.val + 1) - T i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hwT i
    rw [h1, Fin.sum_univ_eq_sum_range (fun j => T (j + 1) - T j) (n + 1),
      Finset.sum_range_sub T (n + 1), hT_last, hT_zero]
    ring
  -- increments at non-last indices
  have hw_succ : ∀ (i : Fin (n + 1)) (hi : i.val < n),
      w i = S ⟨i.val + 1, Nat.succ_lt_succ hi⟩ - S i := by
    intro i hi
    rw [hwT i, hT_eq (i.val + 1) (Nat.succ_le_of_lt hi), hT_eq i.val (le_of_lt hi)]
  have hw_last : w (Fin.last n) = -S (Fin.last n) := by
    rw [hwT (Fin.last n), Fin.val_last, hT_last]
    have hTn : T n = S (Fin.last n) := by
      rw [hT_eq n le_rfl]
      exact congrArg S (Fin.ext rfl)
    rw [hTn]
    ring
  -- the event bound from a sign pattern
  have hmain : ∀ k : Fin (n + 1),
      (∀ i : Fin (n + 1), i < k → 0 ≤ w i) →
      (∀ i : Fin (n + 1), k ≤ i → w i ≤ 0) →
      ∃ k' : Fin (n + 1),
        (∑ i ∈ Finset.univ.filter (fun j : Fin (n + 1) => j < k'), w i) = S k' ∧
        ∀ event : Finset (Fin (n + 1)), |∑ i ∈ event, w i| ≤ S k' := by
    intro k hpos hneg
    refine ⟨k, hpref k, ?_⟩
    intro event
    have hsplit := Finset.sum_filter_add_sum_filter_not event (fun i : Fin (n + 1) => i < k) w
    have hA_nonneg : 0 ≤ ∑ i ∈ event.filter (fun i : Fin (n + 1) => i < k), w i := by
      apply Finset.sum_nonneg
      intro i hi
      exact hpos i (Finset.mem_filter.mp hi).2
    have hB_nonpos : ∑ i ∈ event.filter (fun i : Fin (n + 1) => ¬ i < k), w i ≤ 0 := by
      apply Finset.sum_nonpos
      intro i hi
      exact hneg i (not_lt.mp (Finset.mem_filter.mp hi).2)
    have hA_le : ∑ i ∈ event.filter (fun i : Fin (n + 1) => i < k), w i ≤ S k := by
      calc ∑ i ∈ event.filter (fun i : Fin (n + 1) => i < k), w i
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i < k), w i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro i hi
              obtain ⟨_, hp⟩ := Finset.mem_filter.mp hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            · intro i hi _
              exact hpos i (Finset.mem_filter.mp hi).2
        _ = S k := hpref k
    have hB_ge : -(S k) ≤ ∑ i ∈ event.filter (fun i : Fin (n + 1) => ¬ i < k), w i := by
      have hcomp : (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => ¬ i < k), w i) = -S k := by
        have htot := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin (n + 1))) (fun i => i < k) w
        rw [hpref k, htotal] at htot
        linarith
      rw [← hcomp]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (s := event.filter (fun i : Fin (n + 1) => ¬ i < k))
        (t := Finset.univ.filter (fun i : Fin (n + 1) => ¬ i < k))
        (f := fun i => -w i)
        (by
          intro i hi
          obtain ⟨_, hp⟩ := Finset.mem_filter.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        (by
          intro i hi _
          have hki : k ≤ i := not_lt.mp (Finset.mem_filter.mp hi).2
          exact neg_nonneg.mpr (hneg i hki))
      rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at hle
      linarith
    rw [← hsplit]
    apply abs_le.mpr
    exact ⟨by linarith, by linarith⟩
  by_cases hfeq : slow = fast
  · -- both response rates coincide: everything vanishes
    have hw0 : ∀ i, w i = 0 := by
      intro i
      simp [w, mass, hfeq]
    refine hmain 0 ?_ ?_
    · intro i hi
      exact absurd hi (not_lt.mpr (Fin.zero_le i))
    · intro i _
      rw [hw0 i]
  · by_cases hslow0 : slow = 0
    · -- `slow = 0`: the gap is monotone increasing
      have hfastpos : 0 < fast := by
        have h0 : 0 ≤ fast := by linarith
        have hne : fast ≠ 0 := by
          intro h
          exact hfeq (by linarith)
        exact lt_of_le_of_ne h0 (Ne.symm hne)
      have hmono_all : ∀ x y : ℝ, x ≤ y → gap x ≤ gap y := by
        intro x y hxy
        have h1 : -fast * y ≤ -fast * x := by nlinarith
        have h2 : Real.exp (-fast * y) ≤ Real.exp (-fast * x) := Real.exp_le_exp.mpr h1
        simp only [gap, hslow0, neg_zero, zero_mul, Real.exp_zero]
        linarith
      have hSmono : ∀ i j : Fin (n + 1), i ≤ j → S i ≤ S j := by
        intro i j hij
        exact hmono_all (cut i) (cut j) (horder hij)
      refine hmain (Fin.last n) ?_ ?_
      · intro i hi
        have hi_val : i.val < n := by
          have hilt : i < Fin.last n := hi
          exact (Fin.lt_def.mp hilt).trans_eq (Fin.val_last n)
        rw [hw_succ i hi_val]
        have hle : S i ≤ S ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ := by
          apply hSmono
          exact Fin.le_def.mpr (Nat.le_succ i.val)
        linarith
      · intro i hi
        have hi_eq : i = Fin.last n := le_antisymm (Fin.le_last i) hi
        rw [hi_eq, hw_last]
        exact neg_nonpos.mpr (hS_nonneg (Fin.last n))
    · -- `0 < slow < fast`: gap is unimodal with peak `p`
      have hslowpos : 0 < slow := lt_of_le_of_ne hs (Ne.symm hslow0)
      have hlt_sf : slow < fast := lt_of_le_of_ne hf hfeq
      have hfastpos : 0 < fast := by linarith
      have hb_a : 0 < fast - slow := by linarith
      have hratio : 1 < fast / slow := (one_lt_div hslowpos).mpr hlt_sf
      have hlogdiv : Real.log (fast / slow) = Real.log fast - Real.log slow :=
        Real.log_div (ne_of_gt hfastpos) (ne_of_gt hslowpos)
      set p : ℝ := Real.log (fast / slow) / (fast - slow) with hp_def
      have hp_eq : (fast - slow) * p = Real.log fast - Real.log slow := by
        rw [hp_def, hlogdiv]
        field_simp
      have hp_key : Real.log fast - Real.log slow = (fast - slow) * p := hp_eq.symm
      have hp_exp : slow * Real.exp (-slow * p) = fast * Real.exp (-fast * p) := by
        refine Real.log_injOn_pos (mul_pos hslowpos (Real.exp_pos _))
          (mul_pos hfastpos (Real.exp_pos _)) ?_
        rw [Real.log_mul (ne_of_gt hslowpos) (Real.exp_ne_zero _),
            Real.log_mul (ne_of_gt hfastpos) (Real.exp_ne_zero _),
            Real.log_exp, Real.log_exp]
        linarith
      have hderiv : ∀ t : ℝ,
          HasDerivAt gap (fast * Real.exp (-fast * t) - slow * Real.exp (-slow * t)) t := by
        intro t
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-slow * t))
            (Real.exp (-slow * t) * (-slow)) t := by
          have hlin : HasDerivAt (fun t : ℝ => -slow * t) (-slow) t := by
            simpa using (hasDerivAt_id t).const_mul (-slow)
          simpa using hlin.exp
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-fast * t))
            (Real.exp (-fast * t) * (-fast)) t := by
          have hlin : HasDerivAt (fun t : ℝ => -fast * t) (-fast) t := by
            simpa using (hasDerivAt_id t).const_mul (-fast)
          simpa using hlin.exp
        have h := h1.sub h2
        have hval : Real.exp (-slow * t) * (-slow) - Real.exp (-fast * t) * (-fast) =
            fast * Real.exp (-fast * t) - slow * Real.exp (-slow * t) := by ring
        rw [hval] at h
        exact h
      have hderiv_eq : ∀ t : ℝ,
          deriv gap t = fast * Real.exp (-fast * t) - slow * Real.exp (-slow * t) :=
        fun t => (hderiv t).deriv
      have hsign_pos : ∀ t : ℝ, 0 < deriv gap t ↔ t < p := by
        intro t
        rw [hderiv_eq t, sub_pos]
        have hA : 0 < slow * Real.exp (-slow * t) := mul_pos hslowpos (Real.exp_pos _)
        have hB : 0 < fast * Real.exp (-fast * t) := mul_pos hfastpos (Real.exp_pos _)
        rw [← Real.log_lt_log_iff hA hB,
          Real.log_mul (ne_of_gt hslowpos) (Real.exp_ne_zero _),
          Real.log_mul (ne_of_gt hfastpos) (Real.exp_ne_zero _),
          Real.log_exp, Real.log_exp]
        have hiff : Real.log slow + (-slow) * t < Real.log fast + (-fast) * t ↔
            (fast - slow) * t < (fast - slow) * p := by
          constructor <;> intro h <;> linarith
        rw [hiff, mul_lt_mul_iff_right₀ hb_a]
      have hsign_neg : ∀ t : ℝ, deriv gap t < 0 ↔ p < t := by
        intro t
        rw [hderiv_eq t, sub_neg]
        have hA : 0 < slow * Real.exp (-slow * t) := mul_pos hslowpos (Real.exp_pos _)
        have hB : 0 < fast * Real.exp (-fast * t) := mul_pos hfastpos (Real.exp_pos _)
        rw [← Real.log_lt_log_iff hB hA,
          Real.log_mul (ne_of_gt hfastpos) (Real.exp_ne_zero _),
          Real.log_mul (ne_of_gt hslowpos) (Real.exp_ne_zero _),
          Real.log_exp, Real.log_exp]
        have hiff : Real.log fast + (-fast) * t < Real.log slow + (-slow) * t ↔
            (fast - slow) * p < (fast - slow) * t := by
          constructor <;> intro h <;> linarith
        rw [hiff, mul_lt_mul_iff_right₀ hb_a]
      have hcont : Continuous gap := by
        change Continuous (fun t : ℝ => Real.exp (-slow * t) - Real.exp (-fast * t))
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hstrict_mono : StrictMonoOn gap (Set.Iic p) := by
        refine strictMonoOn_of_deriv_pos (convex_Iic p) hcont.continuousOn ?_
        intro x hx
        rw [interior_Iic] at hx
        exact (hsign_pos x).mpr (by simpa using hx)
      have hstrict_anti : StrictAntiOn gap (Set.Ici p) := by
        refine strictAntiOn_of_deriv_neg (convex_Ici p) hcont.continuousOn ?_
        intro x hx
        rw [interior_Ici] at hx
        exact (hsign_neg x).mpr (by simpa using hx)
      have hmono_G : ∀ x y : ℝ, x ≤ y → y ≤ p → gap x ≤ gap y := by
        intro x y hxy hyp
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · exact (hstrict_mono (le_trans hxy hyp) hyp hlt).le
      have hanti_G : ∀ x y : ℝ, p ≤ x → x ≤ y → gap y ≤ gap x := by
        intro x y hpx hxy
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · exact le_rfl
        · exact (hstrict_anti hpx (le_trans hpx hxy) hlt).le
      have hcross_right : ∀ x y : ℝ, x ≤ y → gap y < gap x → p < y := by
        intro x y hxy hlt
        by_contra h
        exact absurd hlt (not_lt.mpr (hmono_G x y hxy (not_lt.mp h)))
      have hcross_left : ∀ x y : ℝ, x ≤ y → gap x < gap y → x < p := by
        intro x y hxy hlt
        by_contra h
        exact absurd hlt (not_lt.mpr (hanti_G x y (not_lt.mp h) hxy))
      obtain ⟨k, _, hk_max⟩ := Finset.exists_max_image
        (Finset.univ : Finset (Fin (n + 1))) (fun i => S i) Finset.univ_nonempty
      have hSkmax : ∀ i : Fin (n + 1), S i ≤ S k := fun i => hk_max i (Finset.mem_univ i)
      have hpos : ∀ i : Fin (n + 1), i < k → 0 ≤ w i := by
        intro i hi
        have hi_val : i.val < n := by
          have hilt : i < Fin.last n := lt_of_lt_of_le hi (Fin.le_last k)
          exact (Fin.lt_def.mp hilt).trans_eq (Fin.val_last n)
        rw [hw_succ i hi_val]
        have hle : S i ≤ S ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ := by
          by_contra hnot
          have hlt' : S ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ < S i := lt_of_not_ge hnot
          have hsucc_le_k : (⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ : Fin (n + 1)) ≤ k := by
            apply Fin.le_def.mpr
            exact Nat.succ_le_of_lt (Fin.lt_def.mp hi)
          have hcut_le : cut i ≤ cut ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ :=
            horder (Fin.le_def.mpr (Nat.le_succ i.val))
          have hp_lt : p < cut ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ :=
            hcross_right (cut i) (cut ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩) hcut_le hlt'
          have hdec : S k ≤ S ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ :=
            hanti_G _ _ (le_of_lt hp_lt) (horder hsucc_le_k)
          have hmax_succ := hSkmax ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩
          have hmax_i := hSkmax i
          linarith
        linarith
      have hneg : ∀ i : Fin (n + 1), k ≤ i → w i ≤ 0 := by
        intro i hki
        by_cases hi_last : i = Fin.last n
        · rw [hi_last, hw_last]
          exact neg_nonpos.mpr (hS_nonneg (Fin.last n))
        · have hi_val : i.val < n := by
            have hilt : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi_last
            exact (Fin.lt_def.mp hilt).trans_eq (Fin.val_last n)
          rw [hw_succ i hi_val]
          have hle : S ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ ≤ S i := by
            by_contra hnot
            have hlt' : S i < S ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ := lt_of_not_ge hnot
            have hcut_le : cut i ≤ cut ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩ :=
              horder (Fin.le_def.mpr (Nat.le_succ i.val))
            have hx_lt : cut i < p :=
              hcross_left (cut i) (cut ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩) hcut_le hlt'
            have hinc : S k ≤ S i := hmono_G _ _ (horder hki) (le_of_lt hx_lt)
            have hmax_i := hSkmax i
            have hmax_succ := hSkmax ⟨i.val + 1, Nat.succ_lt_succ hi_val⟩
            linarith
          linarith
      exact hmain k hpos hneg
