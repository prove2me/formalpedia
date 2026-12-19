-- Prove2me | solution 1 for OnlineSelfishLB.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:33:10.960415+00:00
-- url     : https://prove2.me/submissions/c041efe5-08ff-4bdf-90b2-61852f6dac29

import Mathlib
import Definitions.hex_dc.hex_8a.Def_OnlineSelfishLB_LevelAlg
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

open OnlineSelfishLB Finset
noncomputable section

variable {m n : ℕ} {s : Fin m → ℝ} {p : Fin n → ℝ}

private lemma rnd_pos (x : ℝ) : 0 < roundSpeed x := by
  unfold roundSpeed
  positivity

private lemma rnd_le {x : ℝ} (hx : 0 < x) : roundSpeed x ≤ x := by
  simpa [roundSpeed] using Int.zpow_log_le_self (by decide : 1 < 2) hx

private lemma lt_rnd (x : ℝ) : x < 2 * roundSpeed x := by
  simpa [roundSpeed, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm] using
    Int.lt_zpow_succ_log_self (by decide : 1 < 2) x

private lemma gpos (s : Fin m → ℝ) (k : ℕ) : 0 < groupSpeed s k :=
  div_pos (rnd_pos _) (by positivity)

private lemma fastest (hm : 0 < m) (s : Fin m → ℝ) :
    ∃ i, ∀ k, i ∈ feasibleSet s k ∧ roundSpeed (s i) = groupSpeed s 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := s)
  refine ⟨i, fun k => ?_⟩
  simp only [feasibleSet, mem_filter, mem_univ, true_and, groupSpeed, topSpeed, ← hi,
    Nat.sub_self, pow_zero, div_one, and_true]
  exact div_le_self (rnd_pos _).le (one_le_pow₀ (by norm_num))

private lemma upper (s : Fin m → ℝ) (i : Fin m) : s i ≤ 2 * groupSpeed s 1 := by
  simpa [groupSpeed, topSpeed] using
    (le_ciSup (Set.finite_range s).bddAbove i).trans (lt_rnd (⨆ i, s i)).le

private lemma level_bounds (s : Fin m → ℝ) (l x : ℝ) :
    1 ≤ jobLevel s l x ∧ jobLevel s l x ≤ numGroups m ∧
    (jobLevel s l x ≠ 1 → x ≤ groupSpeed s (jobLevel s l x) * l) ∧
    (jobLevel s l x < numGroups m → groupSpeed s (jobLevel s l x) / 2 * l < x) := by
  classical
  let P := fun k => x ≤ groupSpeed s k * l
  let a := Nat.findGreatest P (numGroups m)
  change 1 ≤ max 1 a ∧ max 1 a ≤ numGroups m ∧ (max 1 a ≠ 1 → P (max 1 a)) ∧ _
  have ha : a ≤ numGroups m := Nat.findGreatest_le _
  refine ⟨le_max_left _ _, max_le (by unfold numGroups; omega) ha, ?_, ?_⟩
  · intro h
    rw [max_eq_right (by omega : 1 ≤ a)]
    exact Nat.findGreatest_of_ne_zero rfl (show a ≠ 0 by omega)
  · intro hk
    let k := jobLevel s l x
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk2 : a ≤ k := le_max_right _ _
    have he : groupSpeed s (k+1) = groupSpeed s k / 2 := by
      unfold groupSpeed
      rw [Nat.add_sub_cancel, ← div_mul_eq_div_div, ← pow_succ, Nat.sub_add_cancel hk1]
    change groupSpeed s k / 2 * l < x
    rw [← he]
    exact lt_of_not_ge (show ¬ P (k+1) from Nat.findGreatest_is_greatest
      (show a < k+1 by omega) hk)

private lemma until_bounds {l v : ℝ} (hl : 0 < l) (hv : l < v) :
    2*l ≤ doubleUntil l v ∧ v ≤ doubleUntil l v ∧ doubleUntil l v ≤ 2*v := by
  classical
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt (v/l) (by norm_num : (1:ℝ) < 2)
  have h : ∃ z : ℕ, v ≤ l * 2^z := ⟨z, by rw [mul_comm]; exact ((div_lt_iff₀ hl).mp hz).le⟩
  unfold doubleUntil
  rw [dif_pos h]
  have hi := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he, pow_zero, mul_one] at hi; exact (not_lt.mpr hi hv).elim
  | succ t =>
    have ht := lt_of_not_ge (Nat.find_min h (show t < Nat.find h by omega))
    rw [he] at hi
    refine ⟨?_, hi, ?_⟩
    · rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) hl.le
    · rw [pow_succ, ← mul_assoc, mul_comm 2]
      exact mul_le_mul_of_nonneg_right ht.le (by norm_num)

private def earlier (p : Fin n → ℝ) (A : Fin n → Fin m) (S : Finset (Fin m)) (t : ℕ) :=
  ∑ j : Fin n, if j.val < t ∧ A j ∈ S then p j else 0

private lemma earlier_add (p : Fin n → ℝ) (A : Fin n → Fin m) (S : Finset (Fin m))
    (j : Fin n) : earlier p A S (j.val+1) = earlier p A S j.val +
      if A j ∈ S then p j else 0 := by
  unfold earlier
  rw [← sum_ite_eq' univ j (fun i => if A i ∈ S then p i else 0) |>.trans (if_pos (mem_univ j)),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = j
  · subst i; simp
  · have : i.val ≠ j.val := fun e => hi (Fin.ext e)
    simp [hi, show i.val < j.val + 1 ↔ i.val < j.val by omega]

private lemma earlier_bound (hp : ∀ j, 0 < p j) (A : Fin n → Fin m) (S : Finset (Fin m))
    (t : ℕ) : earlier p A S t ≤ ∑ i ∈ S, load p A i := by
  unfold earlier load
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_eq]
  split_ifs with h h' h' <;> first | exact le_rfl | exact (hp _).le | tauto

private def unitVec (w : ℝ → ℝ) (s : Fin m → ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  propShare w s (feasibleSet s k) i / roundSpeed (s i)

variable {w : ℝ → ℝ} {N : Finset (Fin m) → (Fin m → ℝ) → ℝ}
  {cap : ℕ → ℝ} {A : Fin n → Fin m} {T : ℝ}

private structure Capacity (s : Fin m → ℝ) (p : Fin n → ℝ) (w : ℝ → ℝ)
    (N : Finset (Fin m) → (Fin m → ℝ) → ℝ) (cap : ℕ → ℝ) (A : Fin n → Fin m) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  each : ∀ j, p j ≤ s (A j) * T
  top : ∀ k, groupSpeed s 1 ≤ cap k
  norm : ∀ k a, 0 ≤ a → N (feasibleSet s k) (fun i => a * unitVec w s k i) = a / cap k
  work : ∀ k, ∑ i ∈ feasibleSet s k, load p A i ≤ 2 * T * cap k

private lemma Capacity.pos (h : Capacity s p w N cap A T) (k : ℕ) : 0 < cap k :=
  (gpos s 1).trans_le (h.top k)

private lemma Capacity.job (h : Capacity s p w N cap A T) (j : Fin n) :
    p j / groupSpeed s 1 ≤ 2*T := by
  rw [div_le_iff₀ (gpos s 1)]
  exact (h.each j).trans ((mul_le_mul_of_nonneg_right (upper s (A j)) h.nonneg).trans_eq (by ring))

private lemma guess_bound (h : Capacity s p w N cap A T)
    (hp : ∀ j, 0 < p j) (t : ℕ) (ht : t+1 ≤ n) :
    let st := levelStateBefore w N s (extendSeq p) (t+1)
    0 < st.lam ∧ st.lam ≤ 8*T ∧
    ∃ a : ℕ → ℝ, (∀ k, 0 ≤ a k) ∧ (∀ k i, st.C k i = a k * unitVec w s k i) ∧
      (4*T ≤ st.lam → ∀ k, k < numGroups m → a k ≤ earlier p A (feasibleSet s k) (t+1)) := by
  classical
  induction t with
  | zero =>
    let j : Fin n := ⟨0, ht⟩
    simp only [levelStateBefore, show extendSeq p 0 = p j from dif_pos ht]
    refine ⟨div_pos (hp j) (gpos _ _), (h.job j).trans (by linarith [h.nonneg]),
      fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
    intro _ k _
    exact sum_nonneg fun i _ => by split <;> [exact (hp _).le; exact le_rfl]
  | succ t ih =>
    let j : Fin n := ⟨t+1, ht⟩
    let st := levelStateBefore w N s (extendSeq p) (t+1)
    obtain ⟨hl,hu,a,ha,hC,hsmall⟩ := ih (by omega)
    let k := jobLevel s st.lam (p j)
    let b := fun r => a r + if r = k then p j else 0
    have hb (r) : 0 ≤ b r := add_nonneg (ha _) (by split <;> [exact (hp _).le; exact le_rfl])
    have update : (fun r i => if r = k ∧ i ∈ feasibleSet s k then
        st.C r i + propShare w s (feasibleSet s k) i * p j / roundSpeed (s i)
        else st.C r i) = (fun r i => b r * unitVec w s r i) := by
      funext r i
      rw [show st.C r i = _ from hC r i]
      by_cases hr : r = k
      · subst r
        by_cases hi : i ∈ feasibleSet s k
        · simp only [hi, and_self, ↓reduceIte, b, unitVec]; ring
        · simp [hi, b, unitVec, propShare]
      · simp [hr, b]
    have bound (large : 4*T ≤ st.lam) (r : ℕ) (hr : r < numGroups m) :
        b r ≤ earlier p A (feasibleSet s r) (j.val+1) := by
      rw [earlier_add]
      refine add_le_add (hsmall large r hr) ?_
      by_cases e : r = k
      · subst r
        have low := (level_bounds s st.lam (p j)).2.2.2 hr
        have hi : A j ∈ feasibleSet s k := by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra! bad
          have h1 := mul_le_mul_of_nonneg_right
            ((lt_rnd (s (A j))).trans_le (show 2 * roundSpeed (s (A j)) ≤ 2 * groupSpeed s k by linarith)).le h.nonneg
          have h2 := mul_le_mul_of_nonneg_left large (gpos s k).le
          change groupSpeed s k / 2 * st.lam < p j at low
          linarith only [low,h1,h2,h.each j]
        simp [hi]
      · simp only [if_neg e]
        split <;> [exact (hp _).le; exact le_rfl]
    rw [levelStateBefore, show extendSeq p (t+1) = p j from dif_pos ht]
    unfold levelStep
    dsimp only
    have keep : 0 < st.lam ∧ st.lam ≤ 8*T ∧
        ∃ a : ℕ → ℝ, (∀ r, 0 ≤ a r) ∧ (∀ r i, b r * unitVec w s r i = a r * unitVec w s r i) ∧
          (4*T ≤ st.lam → ∀ r, r < numGroups m → a r ≤ earlier p A (feasibleSet s r) (j.val+1)) :=
      ⟨hl,hu,b,hb,fun _ _ => rfl,bound⟩
    split
    · rename_i hk
      split
      · rename_i big
        obtain ⟨hd,_,hd'⟩ := until_bounds hl big
        refine ⟨by dsimp; linarith, by dsimp; linarith [h.job j, h.nonneg],
          fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
        intro _ r _
        exact sum_nonneg fun i _ => by split <;> [exact (hp _).le; exact le_rfl]
      · split
        · rename_i hover
          have nr := (congrArg (N (feasibleSet s k)) (congrFun update k)).trans (h.norm k _ (hb k))
          have sm : st.lam < 4*T := by
            by_contra! large
            have hk' : k ≤ numGroups m - 1 := hk
            have hwork := (bound large k (by unfold numGroups at hk' ⊢; omega)).trans
              ((earlier_bound hp _ _ _).trans (h.work k))
            have : st.lam < b k / cap k := lt_of_lt_of_eq hover nr
            linarith only [large, this, (div_le_iff₀ (h.pos k)).mpr hwork, h.nonneg]
          refine ⟨mul_pos (by norm_num) hl, by dsimp; change 2 * st.lam ≤ _; linarith,
            fun _ => 0, fun _ => le_rfl, by simp, ?_⟩
          intro _ r _
          exact sum_nonneg fun i _ => by split <;> [exact (hp _).le; exact le_rfl]
        · rw [update]; exact keep
    · rw [update]; exact keep

private def speedSum (s : Fin m → ℝ) (k : ℕ) :=
  ∑ i ∈ feasibleSet s k, roundSpeed (s i)

private lemma infinity_capacity (hm : 0 < m) (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) :
    ∃ A, Capacity s p id alg1Norm (speedSum s) A (optMakespan s p) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨A,hA⟩ := exists_eq_ciInf_of_finite (f := fun A => makespan (completion s p A))
  have hload (i) : load p A i ≤ s i * optMakespan s p := by
    rw [mul_comm, ← div_le_iff₀ (hs i)]
    exact (le_ciSup (Set.finite_range (completion s p A)).bddAbove i).trans_eq hA
  obtain ⟨i₀,hi⟩ := fastest hm s
  have hT : 0 ≤ optMakespan s p := by
    apply nonneg_of_mul_nonneg_right _ (hs i₀)
    exact (sum_nonneg fun j _ => (hp j).le).trans (hload i₀)
  have top (k) : groupSpeed s 1 ≤ speedSum s k := by
    rw [← (hi k).2]
    exact single_le_sum (f := fun i => roundSpeed (s i)) (fun _ _ => (rnd_pos _).le) (hi k).1
  refine ⟨A,hT,?_,top,?_,?_⟩
  · intro j
    exact (single_le_sum (f := p) (fun _ _ => (hp _).le)
      (show j ∈ univ.filter (fun i => A i = A j) by simp)).trans (hload _)
  · intro k a _
    have he : (feasibleSet s k).Nonempty := ⟨i₀, (hi k).1⟩
    unfold alg1Norm
    rw [dif_pos he]
    have eu (i) (hi : i ∈ feasibleSet s k) : a * unitVec id s k i = a / speedSum s k := by
      simp only [unitVec, propShare, hi, ↓reduceIte, id_eq, speedSum]
      rw [div_right_comm, div_self (rnd_pos _).ne', ← mul_div_assoc, mul_one]
    exact le_antisymm (sup'_le _ _ (fun i hi => (eu i hi).le))
      ((eu i₀ (hi k).1).symm.le.trans (le_sup' (fun i => a * unitVec id s k i) (hi k).1))
  · intro k
    unfold speedSum
    rw [mul_sum]
    refine sum_le_sum fun i _ => (hload i).trans ?_
    linarith only [mul_le_mul_of_nonneg_right (lt_rnd (s i)).le hT]

private lemma feasible (h : Capacity s p w N cap A T) (hm : 0 < m) (hs : ∀ i, 0 < s i)
    (hp : ∀ j, 0 < p j) : SpeedSizeFeasible 8 s p (levelX w N s p) T := by
  intro i j hx
  have claim (k : ℕ) (hk : k ≤ numGroups m) (hi : i ∈ feasibleSet s k)
      (hsize : k ≠ 1 → p j ≤ groupSpeed s k * (8*T)) :
      p j ≤ 8 * s i * T ∧ (⨆ i, s i) / (8 * m) ≤ s i := by
    have hle := ((mem_filter.mp hi).2).trans (rnd_le (hs i))
    constructor
    · by_cases e : k = 1
      · subst k
        have hu := (div_le_iff₀ (gpos s 1)).mp (h.job j)
        linarith only [hu, mul_le_mul_of_nonneg_right hle h.nonneg,
          mul_nonneg (hs i).le h.nonneg]
      · linarith only [hsize e, mul_le_mul_of_nonneg_right hle h.nonneg]
    · have hpow : (2 : ℝ)^(k-1) ≤ m := by
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
          (show k-1 ≤ Nat.log 2 m by unfold numGroups at hk; omega)).trans
            (Nat.pow_log_le_self 2 hm.ne')
      have hu := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(k-1))).mp hle
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 8*m)]
      have ht : (⨆ i, s i) < 2 * topSpeed s := lt_rnd _
      linarith only [hu, ht, mul_le_mul_of_nonneg_left hpow (hs i).le,
        mul_nonneg (hs i).le (Nat.cast_nonneg (α := ℝ) m)]
  unfold levelX levelFrac at hx
  split at hx
  · apply claim 1 (by unfold numGroups; omega) _ (by simp)
    split at hx <;> [assumption; exact (lt_irrefl _ hx).elim]
  · rename_i hj
    let l := levelLam w N s (extendSeq p) j.val
    have hl : l ≤ 8*T := by
      unfold l levelLam
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [ht]
      exact (guess_bound h hp t (by omega)).2.1
    rw [show extendSeq p j.val = p j from dif_pos j.isLt] at hx
    obtain ⟨_, hk,hsz,_⟩ := level_bounds s l (p j)
    apply claim _ hk _ (fun h' => (hsz h').trans (mul_le_mul_of_nonneg_left hl (gpos _ _).le))
    unfold propShare at hx
    split at hx <;> [assumption; exact (lt_irrefl _ hx).elim]

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ),
      (∀ i, 0 < s i) → (∀ j, 0 < p j) →
        SpeedSizeFeasible c s p (alg1X s p) (optMakespan s p) := by
  refine ⟨8, by norm_num, ?_⟩
  intro m n hm s p hs hp
  obtain ⟨A,h⟩ := infinity_capacity hm hs hp
  exact feasible h hm hs hp
