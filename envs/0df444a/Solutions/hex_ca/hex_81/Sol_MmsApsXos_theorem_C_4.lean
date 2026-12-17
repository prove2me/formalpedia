-- Prove2me | solution 1 for MmsApsXos.theorem_C_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:40:39.572091+00:00
-- url     : https://prove2.me/submissions/7941a972-b0fb-4697-a34f-bcc4d3276934
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b1.hex_fc.Thm_MmsApsXos_theorem_B_1
open Finset MmsApsXos AnyPriceShare.Bidding
private lemma choices {n m : ℕ} [NeZero n] (v : Fin n → Finset (Fin m) → ℝ)
    (lam : Fin n → Finset (Fin m) → ℝ) (a : ℝ) : ∃ c : AChoices n m, c.Valid v lam a := by
  classical
  let pick (s : AState n m) := if h : s.active.Nonempty then
    (s.active.exists_max_image (s.beta v lam) h).choose else 0
  let split (s : AState n m) (i : Fin n) (S : Finset (Fin m)) :=
    if h : ∃ l, IsA3Split (v i) a (s.filt i S) l then h.choose else []
  let supp (j : Fin n) := (univ.filter (fun S => 0 < lam j S)).toList
  let val (s : AState n m) (j : Fin n) (B T : Finset (Fin m)) := v (pick s) (B ∩ s.filt j T)
  let order (s : AState n m) (j : Fin n) (B : Finset (Fin m)) :=
    (supp j).mergeSort (fun S T => decide (val s j B T ≤ val s j B S))
  refine ⟨⟨pick,split,order⟩,?_,?_,?_⟩
  · intro s hs
    simpa [pick,hs] using (s.active.exists_max_image (s.beta v lam) hs).choose_spec
  · intro s i S _ h
    simpa [split,h] using h.choose_spec
  · intro s j B
    have hp := List.mergeSort_perm (supp j) (fun S T => decide (val s j B T ≤ val s j B S))
    refine ⟨hp.nodup_iff.mpr (nodup_toList _),fun S => hp.mem_iff.trans (by simp [supp]),?_⟩
    simpa [order,val] using List.pairwise_mergeSort
      (le := fun S T => decide (val s j B T ≤ val s j B S))
      (by simp; intro x y z h h'; exact h'.trans h)
      (by simp; intro x y; exact le_total _ _) (supp j)

private def good {n m : ℕ} (s : AState n m) :=
  (∀ i ∈ s.active, s.bundle i = ∅) ∧
    ∀ i j, i ≠ j → Disjoint (s.bundle i) (s.bundle j)

private lemma good_step {n m : ℕ} {v : Fin n → Finset (Fin m) → ℝ}
    {lam : Fin n → Finset (Fin m) → ℝ} {a c : ℝ} {ch : AChoices n m}
    (hch : ch.Valid v lam a) {s : AState n m} (hs : good s)
    {t : AState n m} (ht : t ∈ (engineStep v lam a c ∅ ch s).support) : good t := by
  classical
  unfold engineStep at ht
  split at ht
  next ha =>
    obtain ⟨B,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    have hm := (hch.1 s ha).1
    constructor
    · intro i hi
      obtain ⟨hi',hi''⟩ := mem_erase.mp hi
      simp [engineUpdate,hi',hi'',hs.1 i hi'']
    · intro i j hij
      have hd := hs.2 i j hij
      simp only [engineUpdate]
      rw [Finset.disjoint_left] at hd ⊢
      intro e he he'
      have hi := hs.1 i
      have hj := hs.1 j
      split_ifs at he he' <;> simp_all [Finset.mem_sdiff]
  next =>
    simpa using (by simpa using ht : t=s) ▸ hs

private lemma traj_good {S : Type} (step : S → PMF S) (init : S) (p : S → Prop) (h : p init)
    (hs : ∀ s, p s → ∀ t ∈ (step s).support, p t)
    (k : ℕ) (ω : Fin (k+1) → S) (hω : ω ∈ (engineTraj step init k).support) :
    p (ω (Fin.last k)) := by
  induction k with
  | zero =>
    simp [engineTraj] at hω
    subst ω
    exact h
  | succ k ih =>
    obtain ⟨η,hη,hl⟩ := (PMF.mem_support_bind_iff _ _ _).mp hω
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hl
    simpa using hs _ (ih η hη) _ ht

private lemma can_complete {n m : ℕ} [NeZero n] {s : AState n m} (hs : good s) :
    ∃ P : Fin m → Fin n, ∀ i, s.bundle i ⊆ allocBundle P i := by
  classical
  let P (e : Fin m) : Fin n := if h : ∃ i, e ∈ s.bundle i then h.choose else 0
  refine ⟨P,fun i e he => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  have h : ∃ j, e ∈ s.bundle j := ⟨i,he⟩
  simp only [P,dif_pos h]
  by_contra hne
  exact disjoint_left.mp (hs.2 _ _ hne) h.choose_spec he

private lemma realize {n m : ℕ} (hn : 2 ≤ n) {v : Fin n → Finset (Fin m) → ℝ}
    {lam : Fin n → Finset (Fin m) → ℝ} {a α c D : ℝ} (hα : 0≤α)
    (hv : ∀ i, DSICHardRev.IsXOS (v i))
    (hlam : ∀ i, IsNormalAPSPartition univ (v i) (1/(n:ℝ)) (lam i))
    (h : ∀ ch : AChoices n m, ch.Valid v lam a →
      ENNReal.ofReal (1-1/(n:ℝ)) ≤ (alg3Law v lam a c D ch).toOuterMeasure
        {ω | ∀ i, α ≤ v i ((ω (Fin.last n)).bundle i)}) :
    ∃ μ : PMF (Fin m → Fin n), ENNReal.ofReal (1-1/(n:ℝ)) ≤ μ.toOuterMeasure
      {P | ∀ i, α * anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (allocBundle P i)} := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ch,hch⟩ := choices v lam a
  let μ := alg3Law v lam a c D ch
  let A : Set (Traj n m) := {ω | ∀ i, α ≤ v i ((ω (Fin.last n)).bundle i)}
  have hn' : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hp : 0 < ENNReal.ofReal (1-1/(n:ℝ)) := ENNReal.ofReal_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr hn'))
  have hne : ¬ Disjoint μ.support A := by
    intro hd
    exact (hp.trans_le (h ch hch)).ne' ((μ.toOuterMeasure_apply_eq_zero_iff A).mpr hd)
  obtain ⟨ω,hω,hA⟩ := Set.not_disjoint_iff.mp hne
  have hg : good (ω (Fin.last n)) := by
    apply traj_good _ (alg3Init v lam D) _ _ _ _ _ hω
    · simp [good,alg3Init]
    · exact fun s hs t ht => good_step hch hs ht
  obtain ⟨P,hP⟩ := can_complete hg
  have hsucc (i : Fin n) : α * anyPriceDual (1/(n:ℝ)) (v i) univ ≤ v i (allocBundle P i) := by
    obtain ⟨W,hW,hw,hvi⟩ := hv i
    have hmi : v i ((ω (Fin.last n)).bundle i) ≤ v i (allocBundle P i) := by
      rw [hvi,hvi]
      exact sup'_le _ _ fun w hw' => (sum_le_sum_of_subset_of_nonneg (hP i) (fun j _ _ => hw w hw' j)).trans (le_sup' _ hw')
    have hnorm := hlam i
    obtain ⟨S,hS⟩ : ∃ S, 0 < lam i S := by
      by_contra! hl
      have hz := sum_eq_zero (s := univ) (fun S _ => le_antisymm (hl S) (hnorm.1.1.1 S))
      linarith [hnorm.1.1.2.2.1]
    have hle := hnorm.1.2 S hS
    rw [(hnorm.2.2.1 S hS).1] at hle
    exact (mul_le_of_le_one_right hα hle).trans ((hA i).trans hmi)
  refine ⟨PMF.pure P,?_⟩
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (by simpa using hsucc)]
  exact (ENNReal.ofReal_le_ofReal (show 1-1/(n:ℝ) ≤ 1 by linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n)])).trans_eq (by simp)


open Real Set
private lemma crit : ∃ q : ℝ, 11/40<q ∧ q<1/3 ∧
    2*(12*q-3)*log (3*q) = (1-3*q)*(3*log 3-4) := by
  let f (x : ℝ) := 2*(12*x-3)*log (3*x) - (1-3*x)*(3*log 3-4)
  have hc : ContinuousOn f (Icc (69/250) (7/25)) := by
    intro x hx
    have hx' : 69/250 ≤ x := hx.1
    have hp : 3*x ≠ 0 := by linarith
    dsimp [f]
    fun_prop (disch := assumption)
  have hlo : 0 ≤ f (69/250) := by
    have hh := abs_log_sub_add_sum_range_le (x:=43/250) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).1, log_three_lt_d9]
  have hhi : f (7/25) ≤ 0 := by
    have hh := abs_log_sub_add_sum_range_le (x:=4/25) (by norm_num) 5
    norm_num [sum_range_succ] at hh
    dsimp [f]
    norm_num
    linarith [(abs_le.mp hh).2, log_three_gt_d9]
  obtain ⟨q,hq,hfq⟩ := intermediate_value_Icc' (by norm_num : (69/250:ℝ) ≤ 7/25) hc ⟨hhi,hlo⟩
  exact ⟨q,by linarith [hq.1],by linarith [hq.2],sub_eq_zero.mp hfq⟩

theorem solution (α : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n →
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i, IsNormalAPSPartition Finset.univ (v i) (1 / (n : ℝ)) (lam i)) →
        (∀ i, SmallItems Finset.univ (v i) α) →
        ∃ μ : PMF (Fin m → Fin n), ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
          μ.toOuterMeasure
            {P | ∀ i, α * AnyPriceShare.Bidding.anyPriceDual (1 / (n : ℝ)) (v i) Finset.univ ≤
              v i (AnyPriceShare.Bidding.allocBundle P i)} := by
  obtain ⟨ρ,hlo,hhi,hρ⟩ := crit
  have hroot : (12*ρ-3)*Real.log (3*ρ)/(1-3*ρ) = 3*Real.log 3/2-2 := by
    apply (div_eq_iff (by linarith : 1-3*ρ≠0)).mpr
    linarith
  obtain ⟨N,hN⟩ := theorem_B_1 ρ hroot α hα (by linarith)
  refine ⟨max 2 N,?_⟩
  intro n hn m v hv lam hnorm hsmall
  obtain ⟨a,c,D,_,_,_,_,h⟩ := hN n (by omega)
  exact realize (by omega) (by linarith) hv hnorm (h m v hv lam hnorm hsmall)
