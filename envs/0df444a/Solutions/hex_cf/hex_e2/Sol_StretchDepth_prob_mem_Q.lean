-- Prove2me | solution 1 for StretchDepth.prob_mem_Q
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:03:09.917623+00:00
-- url     : https://prove2.me/submissions/4ac33588-5cb6-4f92-8ebb-b421fdda30b4

import Definitions.hex_18.hex_61.Def_StretchDepth_Qset

namespace PMQ
open StretchDepth QAlgorithms

theorem pathQueries_length {ι κ α : Type*} (t : DecisionTree ι κ α) (x : ι → κ) :
    (pathQueries t x).length = t.queries x := by
  induction t with
  | leaf a => rfl
  | node i next ih =>
    simp only [pathQueries, DecisionTree.queries, List.length_cons, ih]; omega

theorem card_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (t : QProc n N M)
    (qR qH : ℕ)
    (hR : ∀ (G : Bits n → Bits N) (T : Bits M → Bool), t.queries (oracle G T) ≤ qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (G : Bits n → Bits N) (Splus : Finset (Bits n)) :
    (Qset H wit t G Splus).card ≤ qR * (1 + qH) := by
  unfold Qset
  refine (Finset.card_biUnion_le).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 1 + qH) (fun q _ => ?_)).trans ?_
  · rcases q with w | y
    · simp
    · dsimp only
      split_ifs
      · refine (List.toFinset_card_le _).trans ?_
        have := hH (wit (freeOn G Splus) y).2 (wit (freeOn G Splus) y).1
        unfold numQueries at this; omega
      · simp
  · rw [Finset.sum_const, smul_eq_mul]
    have h1 := List.toFinset_card_le (pathQueries t (oracle G (testOf H (freeOn G Splus))))
    rw [pathQueries_length] at h1
    have h2 := hR G (testOf H (freeOn G Splus))
    exact Nat.mul_le_mul_right _ (h1.trans h2)

theorem wt_insert {n : ℕ} (p : ℝ) (w : Bits n) (t : Finset (Bits n)) (hw : w ∉ t) :
    p * setWeight p t = (1 - p) * setWeight p (insert w t) := by
  unfold setWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  rw [if_neg hw, if_pos (Finset.mem_insert_self w t)]
  have : ∏ x ∈ Finset.univ.erase w, (if x ∈ t then p else 1 - p) =
      ∏ x ∈ Finset.univ.erase w, (if x ∈ insert w t then p else 1 - p) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    simp only [Finset.mem_insert, Finset.ne_of_mem_erase hx, false_or]
  rw [this]; ring

theorem wt_nonneg {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Bits n)) :
    0 ≤ setWeight p S := by
  unfold setWeight
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs <;> linarith

theorem wt_sum {n : ℕ} (p : ℝ) : ∑ S : Finset (Bits n), setWeight p S = 1 := by
  classical
  have h := Finset.prod_add (fun _ : Bits n => p) (fun _ => 1 - p) Finset.univ
  simp only [add_sub_cancel, Finset.prod_const_one] at h
  rw [h, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold setWeight
  rw [Finset.prod_ite]
  congr 2
  · ext x; simp
  · ext x; simp

theorem planted_sum {n : ℕ} (p : ℝ) (w : Bits n) (h : Finset (Bits n) → ℝ) :
    p * ∑ S : Finset (Bits n), setWeight p S * h (insert w S) =
      ∑ S : Finset (Bits n), setWeight p S * (if w ∈ S then h S else 0) := by
  have hu : (Finset.univ : Finset (Finset (Bits n))) =
      (insert w (Finset.univ.erase w)).powerset := by
    rw [Finset.insert_erase (Finset.mem_univ w), Finset.powerset_univ]
  have hw : w ∉ Finset.univ.erase w := Finset.notMem_erase w _
  rw [hu, Finset.sum_powerset_insert hw, Finset.sum_powerset_insert hw, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  have hnt : ∀ t ∈ (Finset.univ.erase w).powerset, w ∉ t :=
    fun t ht hwt => hw (Finset.mem_powerset.1 ht hwt)
  rw [Finset.sum_congr rfl (fun t ht => show setWeight p t * (if w ∈ t then h t else 0) = 0 by
      rw [if_neg (hnt t ht), mul_zero]), Finset.sum_const_zero, zero_add,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.insert_idem, if_pos (Finset.mem_insert_self w t)]
  have := wt_insert p w t (hnt t ht)
  linear_combination h (insert w t) * this

theorem card_fun_real {n N : ℕ} :
    ((Fintype.card (Bits n → Bits N) : ℕ) : ℝ) = 2 ^ (N * 2 ^ n) := by
  simp [Bits, pow_mul]

theorem inner_bound {n : ℕ} (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (K : ℕ)
    (Q : Finset (Bits n) → Finset (Bits n)) (hK : ∀ U, (Q U).card ≤ K) :
    p * ∑ w : Bits n, ∑ S : Finset (Bits n),
      setWeight p S * (if w ∈ Q (insert w S) then (1 : ℝ) else 0) ≤ K := by
  classical
  rw [Finset.mul_sum]
  calc ∑ w : Bits n, p * ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ Q (insert w S) then (1 : ℝ) else 0)
      = ∑ w : Bits n, ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        exact planted_sum p w (fun U => if w ∈ Q U then (1 : ℝ) else 0)
    _ = ∑ S : Finset (Bits n), setWeight p S *
        ∑ w : Bits n, (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ S : Finset (Bits n), setWeight p S * (K : ℝ) := by
        refine Finset.sum_le_sum fun S _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg p hp0.le hp1 S)
        calc ∑ w : Bits n, (if w ∈ S then (if w ∈ Q S then (1 : ℝ) else 0) else 0)
            ≤ ∑ w : Bits n, (if w ∈ Q S then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs <;> norm_num
          _ = ((Q S).card : ℝ) := by
              rw [Finset.sum_boole]; congr 2; ext x; simp
          _ ≤ K := by exact_mod_cast hK S
    _ = K := by rw [← Finset.sum_mul, wt_sum, one_mul]

theorem main_bound {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N))
    (f : Bits N → QProc n N M) (K : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hK : ∀ (G : Bits n → Bits N) (U : Finset (Bits n)) (z : Bits N),
      (Qset H wit (f z) G U).card ≤ K) :
    probPlanted p (fun G S w z => w ∈ Qset H wit (f z) G (insert w S)) ≤
      K / (p * 2 ^ n) := by
  unfold probPlanted avgPlanted avgGS
  have hc : (0 : ℝ) < 2 ^ (N * 2 ^ n) := by positivity
  have hD : (0 : ℝ) < 2 ^ n * 2 ^ N := by positivity
  have hG : ∀ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
      ((∑ w : Bits n, ∑ z : Bits N,
        if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
        2 ^ (N * 2 ^ n) ≤ K / (p * 2 ^ n) / 2 ^ (N * 2 ^ n) := by
    intro G
    have hz : ∀ z : Bits N, ∑ w : Bits n, ∑ S : Finset (Bits n),
        setWeight p S * (if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) ≤ K / p := by
      intro z
      rw [le_div_iff₀ hp0, mul_comm]
      exact inner_bound p hp0 hp1 K (fun U => Qset H wit (f z) G U) (fun U => hK G U z)
    have hsum : ∑ S : Finset (Bits n), setWeight p S *
        (∑ w : Bits n, ∑ z : Bits N,
          if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) =
        ∑ z : Bits N, ∑ w : Bits n, ∑ S : Finset (Bits n),
          setWeight p S * (if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm]
      rw [Finset.sum_comm]
    have hle : ∑ S : Finset (Bits n), setWeight p S *
        (∑ w : Bits n, ∑ z : Bits N,
          if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) ≤ 2 ^ N * (K / p) := by
      rw [hsum]
      refine (Finset.sum_le_sum fun z _ => hz z).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have : ((Fintype.card (Bits N) : ℕ) : ℝ) = 2 ^ N := by simp [Bits]
      rw [this]
    calc ∑ S : Finset (Bits n), setWeight p S *
          ((∑ w : Bits n, ∑ z : Bits N,
            if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
            2 ^ (N * 2 ^ n)
        = (∑ S : Finset (Bits n), setWeight p S *
          (∑ w : Bits n, ∑ z : Bits N,
            if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0)) /
            (2 ^ n * 2 ^ N) / 2 ^ (N * 2 ^ n) := by
          rw [Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun S _ => ?_
          ring
      _ ≤ 2 ^ N * (K / p) / (2 ^ n * 2 ^ N) / 2 ^ (N * 2 ^ n) := by
          exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hle hD.le) hc.le
      _ = K / (p * 2 ^ n) / 2 ^ (N * 2 ^ n) := by
          congr 1
          rw [div_eq_div_iff hD.ne' (by positivity)]
          field_simp
  have hfin : ∑ G : Bits n → Bits N, ∑ S : Finset (Bits n), setWeight p S *
      ((∑ w : Bits n, ∑ z : Bits N,
        if w ∈ Qset H wit (f z) G (insert w S) then (1 : ℝ) else 0) / (2 ^ n * 2 ^ N)) /
        2 ^ (N * 2 ^ n) ≤ K / (p * 2 ^ n) := by
    refine (Finset.sum_le_sum fun G _ => hG G).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_real]
    rw [mul_div_cancel₀ _ hc.ne']
  beta_reduce
  convert hfin

end PMQ

open StretchDepth PMQ in
theorem solution {n N m M : ℕ} (H : Bits m → RoundTree n N M)
    (wit : PartialAssign n N → Bits M → Bits m × (Bits n → Bits N)) (hwit : IsWitness H wit)
    (f : Bits N → QProc n N M) (qR qH : ℕ)
    (hR : ∀ (z : Bits N) (G : Bits n → Bits N) (T : Bits M → Bool),
      (f z).queries (oracle G T) ≤ qR)
    (hH : ∀ (G : Bits n → Bits N) (x : Bits m), numQueries G (H x) ≤ qH)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (∀ (G : Bits n → Bits N) (Splus : Finset (Bits n)) (z : Bits N),
      (Qset H wit (f z) G Splus).card ≤ qR * (1 + qH)) ∧
    probPlanted p (fun G S w z => w ∈ Qset H wit (f z) G (insert w S)) ≤
      Real.exp (-(p * 2 ^ n) / 8) + 2 * (qR : ℝ) * (1 + (qH : ℝ)) / (p * 2 ^ n) := by
  have hcard : ∀ (G : StretchDepth.Bits n → StretchDepth.Bits N)
      (Splus : Finset (StretchDepth.Bits n)) (z : StretchDepth.Bits N),
      (StretchDepth.Qset H wit (f z) G Splus).card ≤ qR * (1 + qH) :=
    fun G Splus z => card_bound H wit (f z) qR qH (hR z) hH G Splus
  refine ⟨hcard, ?_⟩
  have hb := main_bound H wit f (qR * (1 + qH)) p hp0 hp1 hcard
  have hpos : (0 : ℝ) < p * 2 ^ n := by positivity
  have hK0 : (0 : ℝ) ≤ ((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n) := by positivity
  have he := Real.exp_pos (-(p * 2 ^ n) / 8)
  have h2 : 2 * (qR : ℝ) * (1 + (qH : ℝ)) / (p * 2 ^ n) =
      2 * (((qR * (1 + qH) : ℕ) : ℝ) / (p * 2 ^ n)) := by
    push_cast; ring
  rw [h2]; linarith
