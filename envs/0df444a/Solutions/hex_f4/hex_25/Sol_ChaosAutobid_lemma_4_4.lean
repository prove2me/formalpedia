-- Prove2me | solution 1 for ChaosAutobid.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:36:37.984994+00:00
-- url     : https://prove2.me/submissions/9886d8d6-8213-44c8-816a-29feb3e77e20

import Mathlib
import Definitions.hex_b0.hex_f6.Def_ChaosAutobid_Discrete

namespace ChaosAutobid.Diag

open ChaosAutobid

section General
variable {n k : ℕ} (I : Instance n k) (m : Fin n → ℝ) (j : Fin k)

lemma topBid_eq_of (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hmax : ∀ i, I.bid m i j ≤ I.bid m w j) : I.topBid m j = I.bid m w j := by
  unfold Instance.topBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hres, Option.toFinset_none, Finset.union_empty, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and] at hy
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hpos
    · exact hmax i
  · apply Finset.le_max'
    simp [hres]

lemma numTop_eq_one (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) : I.numTop m j = 1 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  unfold Instance.numTop
  rw [hres, htop]
  have : (Finset.univ.filter (fun i => I.bid m i j = I.bid m w j)) = {w} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact (hstrict i hne).ne h
    · rintro rfl; rfl
  rw [this]
  simp

lemma item_util_winner (w : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) :
    I.val w j * I.alloc m w j - I.payment m w j = I.val w j - I.compBid m w j := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have hnum := numTop_eq_one I m j w hres hpos hstrict
  have ha : I.alloc m w j = 1 := by
    unfold Instance.alloc
    rw [htop, hnum]; simp
  unfold Instance.payment
  rw [ha]; ring

lemma item_util_loser (w i : Fin n) (hres : I.reserve j = none) (hpos : 0 ≤ I.bid m w j)
    (hstrict : ∀ i, i ≠ w → I.bid m i j < I.bid m w j) (hi : i ≠ w) :
    I.val i j * I.alloc m i j - I.payment m i j = 0 := by
  have htop := topBid_eq_of I m j w hres hpos (fun i => by
    by_cases h : i = w
    · rw [h]
    · exact (hstrict i h).le)
  have ha : I.alloc m i j = 0 := by
    unfold Instance.alloc
    rw [htop, if_neg (hstrict i hi).ne]
  unfold Instance.payment
  rw [ha]; ring

/-- For two bidders, the competing bid faced by `w` is the other bidder's bid (if nonnegative). -/
lemma compBid_two (I : Instance 2 k) (m : Fin 2 → ℝ) (j : Fin k) (w : Fin 2)
    (hres : I.reserve j = none) (hnn : 0 ≤ I.bid m (1 - w) j) :
    I.compBid m w j = I.bid m (1 - w) j := by
  unfold Instance.compBid
  have hE : (Finset.univ.erase w) = {1 - w} := by
    ext i; fin_cases w <;> fin_cases i <;> simp
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [hE, hres, Option.toFinset_none, Finset.union_empty, Finset.image_singleton,
      Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hnn
    · exact le_rfl
  · apply Finset.le_max'; simp [hE, hres]

end General

lemma instance9_utility_diag (v : ℝ) (hv : 1 < v) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instance9 v hv).toSystem.utility (fun _ => m) i = v - m := by
  set I := instance9 v hv with hI
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instance9]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then v else 1) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instance9]
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp

lemma instanceRicker_utility_diag (k : ℝ) (hk : 1 < k) (m : ℝ) (hm : 0 < m) (i : Fin 2) :
    (instanceRicker k hk).toSystem.utility (fun _ => m) i = 1 - m / k := by
  set I := instanceRicker k hk with hI
  have hk0 : 0 < k := by linarith
  have hres : ∀ j, I.reserve j = none := fun _ => rfl
  have hbid : ∀ a b : Fin 2, I.bid (fun _ => m) a b = m * (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, Instance.bid, instanceRicker]
  have hval : ∀ a b : Fin 2, I.val a b = (if a = b then 1 else 1 / k) := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [I, instanceRicker]
  have hlt : 1 / k < 1 := by rw [div_lt_one hk0]; exact hk
  have hstrict : ∀ j : Fin 2, ∀ a, a ≠ j → I.bid (fun _ => m) a j < I.bid (fun _ => m) j j := by
    intro j a ha
    rw [hbid, hbid, if_neg ha, if_pos rfl]; nlinarith
  have hpos : ∀ j : Fin 2, 0 ≤ I.bid (fun _ => m) j j := by
    intro j; rw [hbid, if_pos rfl]; positivity
  unfold System.utility Instance.toSystem
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  unfold Instance.utility
  rw [Fin.sum_univ_two]
  have h1 : ∀ j : Fin 2, I.compBid (fun _ => m) j j = m / k := by
    intro j
    rw [compBid_two I _ j j (hres j) (by rw [hbid]; split_ifs <;> positivity), hbid]
    fin_cases j <;> simp <;> ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [item_util_winner I _ 0 0 (hres 0) (hpos 0) (hstrict 0),
      item_util_loser I _ 1 1 0 (hres 1) (hpos 1) (hstrict 1) (by decide), h1, hval]
    simp
  · simp only [Fin.mk_one, Fin.isValue]
    rw [item_util_loser I _ 0 0 1 (hres 0) (hpos 0) (hstrict 0) (by decide),
      item_util_winner I _ 1 1 (hres 1) (hpos 1) (hstrict 1), h1, hval]
    simp

lemma map9_eq (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    map9 v hv η m = m * Real.exp (η * (v - m)) := by
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm]

lemma rickerDiag_eq (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    rickerDiag k hk η m = m * Real.exp (η * (1 - m / k)) := by
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm]

lemma entropicStep9_diag (v : ℝ) (hv : 1 < v) (η m : ℝ) (hm : 0 < m) :
    (instance9 v hv).toSystem.entropicStep η (fun _ => m) = fun _ => map9 v hv η m := by
  funext i
  unfold map9 System.entropicStep
  rw [instance9_utility_diag v hv m hm, instance9_utility_diag v hv m hm]

lemma entropicStepRicker_diag (k : ℝ) (hk : 1 < k) (η m : ℝ) (hm : 0 < m) :
    (instanceRicker k hk).toSystem.entropicStep η (fun _ => m) = fun _ => rickerDiag k hk η m := by
  funext i
  unfold rickerDiag System.entropicStep
  rw [instanceRicker_utility_diag k hk m hm, instanceRicker_utility_diag k hk m hm]


open ChaosAutobid Filter Topology

/-- smooth extension of the diagonal map of (9) -/
noncomputable def f9 (v η : ℝ) (t : ℝ) : ℝ := t * Real.exp (η * (v - t))

lemma f9_pos (v η t : ℝ) (ht : 0 < t) : 0 < f9 v η t := by unfold f9; positivity

lemma map9_eq_f9 (v : ℝ) (hv : 1 < v) (η t : ℝ) (ht : 0 < t) : map9 v hv η t = f9 v η t :=
  map9_eq v hv η t ht

lemma map9_iter_eq (v : ℝ) (hv : 1 < v) (η t : ℝ) (ht : 0 < t) (n : ℕ) :
    (map9 v hv η)^[n] t = (f9 v η)^[n] t ∧ 0 < (f9 v η)^[n] t := by
  induction n with
  | zero => exact ⟨rfl, ht⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨map9_eq_f9 v hv η _ ih.2, f9_pos v η _ ih.2⟩

lemma hasDerivAt_f9 (v η t : ℝ) :
    HasDerivAt (f9 v η) (Real.exp (η * (v - t)) * (1 - η * t)) t := by
  have h1 : HasDerivAt (fun t => η * (v - t)) (-η) t := by
    have := ((hasDerivAt_id t).const_sub v).const_mul η
    simpa using this
  have h2 := (h1.exp)
  have h3 : HasDerivAt (f9 v η) (1 * Real.exp (η * (v - t)) + t * (Real.exp (η * (v - t)) * -η)) t :=
    (hasDerivAt_id t).mul h2
  exact h3.congr_deriv (by ring)

lemma f9_three (v η t : ℝ) :
    (f9 v η)^[3] t = t * Real.exp (η * (3 * v - t - f9 v η t - f9 v η (f9 v η t))) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  unfold f9
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

lemma f9_gt_v (v η t : ℝ) (hη : 1 ≤ η) (ht1 : 1 < t) (htv : t < v) : v < f9 v η t := by
  unfold f9
  have hd : 0 < v - t := by linarith
  have h1 : 1 + η * (v - t) ≤ Real.exp (η * (v - t)) := by
    have := Real.add_one_le_exp (η * (v - t)); linarith
  have h2 : v - t ≤ η * (v - t) := by nlinarith
  have ht0 : 0 < t := by linarith
  have h3 : v < t * (1 + (v - t)) := by nlinarith
  nlinarith

theorem period3_point (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, (map9 v hv η)^[3] m = m ∧ map9 v hv η m ≠ m ∧
      (map9 v hv η)^[2] m ≠ map9 v hv η m := by
  have hη1 : 1 ≤ η := le_trans (le_max_left _ _) hη
  have hηl : Real.log (3 * v - 1) / (v - 1) ≤ η := le_trans (le_max_right _ _) hη
  have hv1 : 0 < v - 1 := by linarith
  set f := f9 v η with hfdef
  set g : ℝ → ℝ := fun t => 3 * v - t - f t - f (f t) with hg
  have hfc : Continuous f := by
    rw [hfdef]; unfold f9; fun_prop
  have hgc : Continuous g := by
    rw [hg]; fun_prop
  -- g(1) < 0
  have hf1 : 3 * v - 1 ≤ f 1 := by
    rw [hfdef]; unfold f9
    rw [one_mul]
    have : Real.log (3 * v - 1) ≤ η * (v - 1) := by
      rw [div_le_iff₀ hv1] at hηl; linarith
    calc 3 * v - 1 = Real.exp (Real.log (3 * v - 1)) := by
          rw [Real.exp_log]; linarith
      _ ≤ _ := Real.exp_le_exp.2 this
  have hg1 : g 1 < 0 := by
    have : 0 < f (f 1) := f9_pos v η _ (f9_pos v η 1 one_pos)
    simp only [hg]; linarith
  -- g(v) = 0
  have hfv : f v = v := by rw [hfdef]; unfold f9; simp
  have hgv : g v = 0 := by simp only [hg]; rw [hfv, hfv]; ring
  -- g'(v) < 0
  set a := 1 - η * v with ha
  have hfd : ∀ t, HasDerivAt f (Real.exp (η * (v - t)) * (1 - η * t)) t := hasDerivAt_f9 v η
  have hfdv : HasDerivAt f a v := by
    have := hfd v; simpa [ha] using this
  have hffd : HasDerivAt (f ∘ f) (a * a) v := by
    have h := (hfd (f v)).comp v hfdv
    rw [hfv] at h
    exact h.congr_deriv (by rw [sub_self, mul_zero, Real.exp_zero, one_mul])
  have hgd : HasDerivAt g (-1 - a - a * a) v := by
    have := (((hasDerivAt_const v (3 * v)).sub (hasDerivAt_id' v)).sub hfdv).sub hffd
    exact this.congr_deriv (by ring)
  have hneg : -1 - a - a * a < 0 := by nlinarith [sq_nonneg (a + 1/2)]
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hgd).eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsl
  obtain ⟨ε, hε, hball⟩ := hsl
  set t0 := v - min (ε / 2) ((v - 1) / 2) with ht0
  have hmin_pos : 0 < min (ε / 2) ((v - 1) / 2) := lt_min (by linarith) (by linarith)
  have ht0v : t0 < v := by rw [ht0]; linarith
  have ht01 : 1 < t0 := by
    rw [ht0]; have := min_le_right (ε / 2) ((v - 1) / 2); linarith
  have hgt0 : 0 < g t0 := by
    have hdist : dist t0 v < ε := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have := min_le_left (ε / 2) ((v - 1) / 2); rw [ht0]; linarith
    have hs := hball hdist (by simp; linarith)
    rw [slope_def_field] at hs
    rw [hgv] at hs
    have hden : t0 - v < 0 := by linarith
    have := (div_neg_iff.1 hs)
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  -- IVT on [1, t0]
  obtain ⟨m, hm, hgm⟩ : ∃ m ∈ Set.Icc 1 t0, g m = 0 :=
    intermediate_value_Icc ht01.le hgc.continuousOn ⟨hg1.le, hgt0.le⟩
  have hm1 : 1 < m := by
    rcases eq_or_lt_of_le hm.1 with h | h
    · rw [← h] at hgm; linarith
    · exact h
  have hmv : m < v := lt_of_le_of_lt hm.2 ht0v
  have hm0 : 0 < m := by linarith
  refine ⟨m, ⟨hm1, hmv⟩, ?_, ?_, ?_⟩
  · rw [(map9_iter_eq v hv η m hm0 3).1, f9_three]
    have : 3 * v - m - f9 v η m - f9 v η (f9 v η m) = 0 := hgm
    rw [this]; simp
  · rw [map9_eq_f9 v hv η m hm0]
    have := f9_gt_v v η m hη1 hm1 hmv; linarith
  · rw [(map9_iter_eq v hv η m hm0 2).1, map9_eq_f9 v hv η m hm0]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have hfm := f9_gt_v v η m hη1 hm1 hmv
    intro h
    -- f (f m) = f m  ⇒ exp(η (v - f m)) = 1 ⇒ f m = v
    have hpos := f9_pos v η m hm0
    rw [show f9 v η (f9 v η m) = f9 v η m * Real.exp (η * (v - f9 v η m)) from rfl] at h
    have h' : Real.exp (η * (v - f9 v η m)) = 1 := by
      have h2 : f9 v η m * Real.exp (η * (v - f9 v η m)) = f9 v η m * 1 := by rw [mul_one]; exact h
      exact mul_left_cancel₀ hpos.ne' h2
    rw [Real.exp_eq_one_iff] at h'
    have : η * (v - f9 v η m) < 0 := by
      have : v - f9 v η m < 0 := by linarith
      nlinarith
    linarith

theorem period3_minimalPeriod (v : ℝ) (hv : 1 < v) (η : ℝ)
    (hη : max 1 (Real.log (3 * v - 1) / (v - 1)) ≤ η) :
    ∃ m ∈ Set.Ioo 1 v, Function.minimalPeriod (map9 v hv η) m = 3 := by
  obtain ⟨m, hm, h3, h1, -⟩ := period3_point v hv η hη
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ⟨m, hm, Function.minimalPeriod_eq_prime h3 h1⟩

end ChaosAutobid.Diag

namespace ChaosAutobid.E44

lemma hasDerivAt_affexp (η v α β x : ℝ) :
    HasDerivAt (fun x => Real.exp (η * (v - x)) * (α * x + β))
      (Real.exp (η * (v - x)) * ((-η * α) * x + (-η * β + α))) x := by
  have h1 : HasDerivAt (fun t => η * (v - t)) (-η) x := by
    have := ((hasDerivAt_id x).const_sub v).const_mul η
    simpa using this
  have h2 : HasDerivAt (fun t => α * t + β) α x := by
    have := ((hasDerivAt_id x).const_mul α).add_const β
    simpa using this
  have h3 := h1.exp.mul h2
  exact h3.congr_deriv (by ring)

lemma deriv_affexp (η v α β : ℝ) :
    deriv (fun x => Real.exp (η * (v - x)) * (α * x + β)) =
      fun x => Real.exp (η * (v - x)) * ((-η * α) * x + (-η * β + α)) := by
  funext x; exact (hasDerivAt_affexp η v α β x).deriv

end ChaosAutobid.E44

open ChaosAutobid in
theorem solution (η : ℝ) (hη : 0 < η) (v : ℝ) (hv : 1 < v) :
    (∀ m : ℝ, 0 < m → map9 v hv η m = m * Real.exp (η * (v - m))) ∧
    ∀ m : ℝ, 0 ≤ m → m ≠ 1 / η →
      schwarzian (fun x => x * Real.exp (η * (v - x))) m < 0 := by
  refine ⟨fun m hm => ChaosAutobid.Diag.map9_eq v hv η m hm, ?_⟩
  intro m _ hm1
  have hG : (fun x => x * Real.exp (η * (v - x))) =
      fun x => Real.exp (η * (v - x)) * (1 * x + 0) := by funext x; ring
  have d1 : deriv (fun x => x * Real.exp (η * (v - x))) =
      fun x => Real.exp (η * (v - x)) * ((-η) * x + 1) := by
    rw [hG, ChaosAutobid.E44.deriv_affexp]; funext x; ring_nf
  have d1' : (fun x => Real.exp (η * (v - x)) * ((-η) * x + 1)) =
      fun x => Real.exp (η * (v - x)) * ((-η) * x + 1) := rfl
  have d2 : iteratedDeriv 2 (fun x => x * Real.exp (η * (v - x))) =
      fun x => Real.exp (η * (v - x)) * ((η ^ 2) * x + (-2 * η)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1, ChaosAutobid.E44.deriv_affexp]
    funext x; ring_nf
  have d3 : iteratedDeriv 3 (fun x => x * Real.exp (η * (v - x))) =
      fun x => Real.exp (η * (v - x)) * ((-η ^ 3) * x + (3 * η ^ 2)) := by
    rw [iteratedDeriv_succ, d2, ChaosAutobid.E44.deriv_affexp]
    funext x; ring_nf
  unfold schwarzian
  rw [d1, d2, d3]
  simp only
  set E := Real.exp (η * (v - m)) with hE
  have hEpos : 0 < E := Real.exp_pos _
  have hs : -η * m + 1 ≠ 0 := by
    intro h; apply hm1; field_simp; linarith
  have key : E * (-η ^ 3 * m + 3 * η ^ 2) / (E * (-η * m + 1)) -
      3 / 2 * (E * (η ^ 2 * m + -2 * η) / (E * (-η * m + 1))) ^ 2 =
      -(η ^ 2 * ((η * m - 2) ^ 2 + 2)) / (2 * (-η * m + 1) ^ 2) := by
    field_simp
    ring
  rw [key]
  apply div_neg_of_neg_of_pos
  · have : 0 < η ^ 2 * ((η * m - 2) ^ 2 + 2) := by positivity
    linarith
  · have : 0 < (-η * m + 1) ^ 2 := by positivity
    linarith
