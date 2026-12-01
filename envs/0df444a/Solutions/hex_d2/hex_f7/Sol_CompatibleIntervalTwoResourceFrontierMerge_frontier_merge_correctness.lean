-- Prove2me | solution 1 for CompatibleIntervalTwoResourceFrontierMerge.frontier_merge_correctness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T21:20:58.582323+00:00
-- url     : https://prove2.me/submissions/963f3871-d99d-4a1b-b73a-ebbd838633d3

import Definitions.hex_51.hex_5d.Def_CompatibleIntervalFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

private theorem truncateCount_fst (A B : ℕ) (xs : List Point) :
    (truncateCount A B xs).1 = xs.map (fun p => (min A p.1, min B p.2)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [truncateCount, ih]

private theorem shiftTruncateCount_fst (A B : ℕ) (w : Point) (xs : List Point) :
    (shiftTruncateCount A B w xs).1 =
      xs.map (fun p => (min A (p.1 + w.1), min B (p.2 + w.2))) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [shiftTruncateCount, ih]

private theorem represents_truncated_map (A B r s : ℕ) (xs : List Point)
    (hr : r ≤ A) (hs : s ≤ B) :
    Represents (xs.map (fun p => (min A p.1, min B p.2))) r s ↔ Represents xs r s := by
  simp only [Represents]
  constructor
  · rintro ⟨q, hq, hrq, hsq⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact ⟨p, hp, (le_trans hrq (Nat.min_le_right _ _)),
      (le_trans hsq (Nat.min_le_right _ _))⟩
  · rintro ⟨p, hp, hrp, hsp⟩
    refine ⟨(min A p.1, min B p.2), List.mem_map.mpr ⟨p, hp, rfl⟩, ?_, ?_⟩
    · exact (Nat.le_min).2 ⟨hr, hrp⟩
    · exact (Nat.le_min).2 ⟨hs, hsp⟩

 theorem candidates_threshold_exact (A B : ℕ) (w : Point) (skip compatiblePrefix : List Point)
    (r s : ℕ) (hr : r ≤ A) (hs : s ≤ B) :
    (Represents (candidates A B w skip compatiblePrefix) r s ↔
      Represents (rawCandidates w skip compatiblePrefix) r s) := by
  rw [candidates, rawCandidates, truncateCount_fst, shiftTruncateCount_fst]
  simp only [Represents, List.mem_append]
  constructor
  · rintro ⟨p, (hp | hp), hrp, hsp⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨q, Or.inl hq, le_trans hrp (Nat.min_le_right _ _),
        le_trans hsp (Nat.min_le_right _ _)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨(q.1 + w.1, q.2 + w.2),
        Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩),
        le_trans hrp (Nat.min_le_right _ _), le_trans hsp (Nat.min_le_right _ _)⟩
  · rintro ⟨p, (hp | hp), hrp, hsp⟩
    · exact ⟨(min A p.1, min B p.2), Or.inl (List.mem_map.mpr ⟨p, hp, rfl⟩),
        (Nat.le_min).2 ⟨hr, hrp⟩, (Nat.le_min).2 ⟨hs, hsp⟩⟩
    · obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hp
      subst p
      exact ⟨(min A (q.1 + w.1), min B (q.2 + w.2)),
        Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩),
        (Nat.le_min).2 ⟨hr, hrp⟩, (Nat.le_min).2 ⟨hs, hsp⟩⟩

 theorem exactFrontier_represents_iff (source output : List Point)
    (h : IsExactFrontier source output) (r s : ℕ) :
    Represents output r s ↔ Represents source r s := by
  constructor
  · rintro ⟨p, hp, hr, hs⟩
    exact ⟨p, h.2.1 p hp, hr, hs⟩
  · rintro ⟨p, hp, hr, hs⟩
    obtain ⟨q, hq, hdom⟩ := h.2.2 p hp
    exact ⟨q, hq, le_trans hr hdom.1, le_trans hs hdom.2⟩

end CompatibleIntervalTwoResourceFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

@[simp] theorem truncateCount_output (A B : ℕ) (xs : List Point) :
    (truncateCount A B xs).1 = xs.map (fun p => (min A p.1, min B p.2)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [truncateCount, ih]

@[simp] theorem truncateCount_steps (A B : ℕ) (xs : List Point) :
    (truncateCount A B xs).2 = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [truncateCount, ih]; omega

@[simp] theorem shiftTruncateCount_output (A B : ℕ) (w : Point) (xs : List Point) :
    (shiftTruncateCount A B w xs).1 =
      xs.map (fun p => (min A (p.1 + w.1), min B (p.2 + w.2))) := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [shiftTruncateCount, ih]

@[simp] theorem shiftTruncateCount_steps (A B : ℕ) (w : Point) (xs : List Point) :
    (shiftTruncateCount A B w xs).2 = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih => simp [shiftTruncateCount, ih]; omega

theorem mapOrderedFirst (xs : List Point) (f : Point → Point)
    (hf : ∀ p q, p.1 ≤ q.1 → (f p).1 ≤ (f q).1)
    (h : xs.Pairwise (fun p q => p.1 ≤ q.1)) :
    (xs.map f).Pairwise (fun p q => p.1 ≤ q.1) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
      have hp := (List.pairwise_cons.mp h)
      apply List.Pairwise.cons
      · intro q hq
        rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
        exact hf p r (hp.1 r hr)
      · exact ih hp.2

theorem truncateCount_ordered (A B : ℕ) (xs : List Point)
    (h : OrderedFrontier xs) :
    (truncateCount A B xs).1.Pairwise (fun p q => p.1 ≤ q.1) := by
  rw [truncateCount_output]
  apply mapOrderedFirst
  · intro p q hpq
    omega
  · exact h.1

theorem shiftTruncateCount_ordered (A B : ℕ) (w : Point) (xs : List Point)
    (h : OrderedFrontier xs) :
    (shiftTruncateCount A B w xs).1.Pairwise (fun p q => p.1 ≤ q.1) := by
  rw [shiftTruncateCount_output]
  apply mapOrderedFirst
  · intro p q hpq
    omega
  · exact h.1

theorem mergeByFirst_steps_le (xs ys : List Point) :
    (mergeByFirst xs ys).2 ≤ xs.length + ys.length := by
  induction xs, ys using mergeByFirst.induct with
  | case1 ys => simp [mergeByFirst]
  | case2 xs hxs => simp [mergeByFirst]
  | case3 p ps q qs hpq tail steps heq ih =>
      simp only [mergeByFirst, if_pos hpq]
      rw [heq]
      simp only [Prod.snd]
      simp only [heq] at ih
      simp at ih
      simp only [List.length_cons]
      omega
  | case4 p ps q qs hpq tail steps heq ih =>
      simp only [mergeByFirst, if_neg hpq]
      rw [heq]
      simp only [Prod.snd]
      simp only [heq] at ih
      simp at ih
      simp only [List.length_cons]
      omega



theorem perm_move_head (x : Point) (pre suf : List Point) :
    (x :: pre ++ suf).Perm (pre ++ x :: suf) := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
      change (x :: a :: (pre ++ suf)).Perm (a :: (pre ++ x :: suf))
      exact (List.Perm.swap a x (pre ++ suf)).trans (List.Perm.cons a ih)

theorem mergeByFirst_output_perm (xs ys : List Point) :
    (mergeByFirst xs ys).1.Perm (xs ++ ys) := by
  induction xs, ys using mergeByFirst.induct with
  | case1 ys => simp [mergeByFirst]
  | case2 xs hxs => simp [mergeByFirst]
  | case3 p ps q qs hpq tail steps heq ih =>
      simp only [mergeByFirst, if_pos hpq]
      rw [heq]
      rw [heq] at ih
      exact List.Perm.cons p ih
  | case4 p ps q qs hpq tail steps heq ih =>
      simp only [mergeByFirst, if_neg hpq]
      rw [heq]
      rw [heq] at ih
      exact (List.Perm.cons q ih).trans (perm_move_head q (p :: ps) qs)

theorem mergeByFirst_ordered (xs ys : List Point)
    (hx : xs.Pairwise (fun p q => p.1 ≤ q.1))
    (hy : ys.Pairwise (fun p q => p.1 ≤ q.1)) :
    (mergeByFirst xs ys).1.Pairwise (fun p q => p.1 ≤ q.1) := by
  induction xs, ys using mergeByFirst.induct with
  | case1 ys =>
      simpa [mergeByFirst] using hy
  | case2 xs hxs =>
      simpa [mergeByFirst] using hx
  | case3 p ps q qs hpq tail steps heq ih =>
      have hxs := List.pairwise_cons.mp hx
      have htail := ih hxs.2 hy
      rw [heq] at htail
      have hperm0 := mergeByFirst_output_perm ps (q :: qs)
      rw [heq] at hperm0
      have hperm : tail.Perm (ps ++ q :: qs) := by
        simpa only [Prod.fst] using hperm0
      have hhead : ∀ z ∈ tail, p.1 ≤ z.1 := by
        intro z hz
        have hz' : z ∈ ps ++ q :: qs := (hperm.mem_iff).mp hz
        rcases List.mem_append.mp hz' with hzps | hzq
        · exact hxs.1 z hzps
        · simp only [List.mem_cons] at hzq
          rcases hzq with rfl | hzqs
          · exact hpq
          · exact le_trans hpq ((List.pairwise_cons.mp hy).1 z hzqs)
      have hout : (mergeByFirst (p :: ps) (q :: qs)).1 = p :: tail := by
        simp [mergeByFirst, hpq, heq]
      rw [hout]
      exact List.Pairwise.cons hhead htail
  | case4 p ps q qs hpq tail steps heq ih =>
      have hxs := List.pairwise_cons.mp hx
      have hys := List.pairwise_cons.mp hy
      have htail := ih hx hys.2
      rw [heq] at htail
      have hperm0 := mergeByFirst_output_perm (p :: ps) qs
      rw [heq] at hperm0
      have hperm : tail.Perm ((p :: ps) ++ qs) := by
        simpa only [Prod.fst] using hperm0
      have hhead : ∀ z ∈ tail, q.1 ≤ z.1 := by
        intro z hz
        have hz' : z ∈ (p :: ps) ++ qs := (hperm.mem_iff).mp hz
        rcases List.mem_append.mp hz' with hzp | hzqs
        · simp only [List.mem_cons] at hzp
          rcases hzp with rfl | hzps
          · exact Nat.le_of_lt (lt_of_not_ge hpq)
          · exact le_trans (Nat.le_of_lt (lt_of_not_ge hpq)) (hxs.1 z hzps)
        · exact hys.1 z hzqs
      have hout : (mergeByFirst (p :: ps) (q :: qs)).1 = q :: tail := by
        simp [mergeByFirst, hpq, heq]
      rw [hout]
      exact List.Pairwise.cons hhead htail

end CompatibleIntervalTwoResourceFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

theorem takeSame_length_le (x : ℕ) (xs : List Point) :
    (takeSame x xs).1.length ≤ xs.length := by
  induction xs with
  | nil => simp [takeSame]
  | cons p ps ih =>
      by_cases h : p.1 = x <;> simp [takeSame, h, ih]

theorem takeSame_reconstruction (x : ℕ) (xs : List Point) :
    (takeSame x xs).1 ++ (takeSame x xs).2.1 = xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      by_cases h : p.1 = x
      · simp only [takeSame, if_pos h]
        rcases hrun : takeSame x ps with ⟨same, rest, steps⟩
        simp only [hrun] at ih ⊢
        exact congrArg (List.cons p) ih
      · simp [takeSame, h]

theorem takeSame_all_keys (x : ℕ) (xs : List Point) :
    ∀ p ∈ (takeSame x xs).1, p.1 = x := by
  induction xs with
  | nil => simp [takeSame]
  | cons p ps ih =>
      by_cases h : p.1 = x
      · simp only [takeSame, if_pos h]
        rcases hrun : takeSame x ps with ⟨same, rest, steps⟩
        simp only [hrun] at ih ⊢
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact h
        · exact ih q hq
      · simp [takeSame, h]

theorem takeSame_steps_le (x : ℕ) (xs : List Point) :
    (takeSame x xs).2.2 ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
      by_cases h : p.1 = x <;> simp [takeSame, h] <;> omega

theorem collapseEqual_fuel_ge_length_length
    (fuel : ℕ) (xs : List Point) (h : xs.length ≤ fuel) :
    (collapseEqual fuel xs).1.length ≤ xs.length := by
  induction fuel generalizing xs with
  | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simp [collapseEqual]
  | succ fuel ih =>
      cases xs with
      | nil => simp [collapseEqual]
      | cons p ps =>
          rcases hsplit : takeSame p.1 ps with ⟨same, rest, steps⟩
          have hrecon : same ++ rest = ps := by
            simpa only [hsplit] using takeSame_reconstruction p.1 ps
          have hlen : same.length + rest.length = ps.length := by
            simpa [List.length_append] using congrArg List.length hrecon
          have hrest : rest.length ≤ fuel := by
            simp only [List.length_cons] at h
            omega
          have ht := ih rest hrest
          rcases htail : collapseEqual fuel rest with ⟨tail, count⟩
          simp only [htail] at ht
          simp only [collapseEqual, hsplit, htail, List.length_cons]
          omega

theorem takeSame_steps_le_same_succ (x : ℕ) (xs : List Point) :
    (takeSame x xs).2.2 ≤ (takeSame x xs).1.length + 1 := by
  induction xs with
  | nil => simp [takeSame]
  | cons p ps ih =>
      by_cases h : p.1 = x
      · simp only [takeSame, if_pos h]
        rcases hrun : takeSame x ps with ⟨same, rest, steps⟩
        simp only [hrun, List.length_cons] at ih ⊢
        omega
      · simp [takeSame, h]

theorem collapseEqual_fuel_ge_length_steps
    (fuel : ℕ) (xs : List Point) (h : xs.length ≤ fuel) :
    (collapseEqual fuel xs).2 ≤ 4 * xs.length := by
  induction fuel generalizing xs with
  | zero =>
      have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simp [collapseEqual]
  | succ fuel ih =>
      cases xs with
      | nil => simp [collapseEqual]
      | cons p ps =>
          rcases hsplit : takeSame p.1 ps with ⟨same, rest, compared⟩
          have hrecon : same ++ rest = ps := by
            simpa only [hsplit] using takeSame_reconstruction p.1 ps
          have hlen : same.length + rest.length = ps.length := by
            simpa [List.length_append] using congrArg List.length hrecon
          have hrest : rest.length ≤ fuel := by
            simp only [List.length_cons] at h
            omega
          have ht := ih rest hrest
          have hcSame : compared ≤ same.length + 1 := by
            simpa only [hsplit] using takeSame_steps_le_same_succ p.1 ps
          rcases htail : collapseEqual fuel rest with ⟨tail, steps⟩
          simp only [htail] at ht
          simp only [collapseEqual, hsplit, htail, List.length_cons]
          omega

lemma foldMax_base_le (xs : List Point) (v : ℕ) :
    v ≤ xs.foldl (fun best q => max best q.2) v := by
  induction xs generalizing v with
  | nil => simp
  | cons p ps ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

lemma foldMax_mem_le (xs : List Point) (v : ℕ) :
    ∀ p ∈ xs, p.2 ≤ xs.foldl (fun best q => max best q.2) v := by
  induction xs generalizing v with
  | nil => simp
  | cons p ps ih =>
      intro q hq
      simp only [List.mem_cons] at hq
      simp only [List.foldl_cons]
      rcases hq with rfl | hq
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldMax_base_le ps _)
      · exact ih _ q hq

lemma foldMax_attained (xs : List Point) (base : Point) :
    ∃ p ∈ base :: xs, p.2 = xs.foldl (fun best q => max best q.2) base.2 := by
  induction xs generalizing base with
  | nil => exact ⟨base, by simp, rfl⟩
  | cons p ps ih =>
      simp only [List.foldl_cons]
      by_cases h : base.2 ≤ p.2
      · rw [Nat.max_eq_right h]
        obtain ⟨q, hq, hval⟩ := ih p
        refine ⟨q, ?_, hval⟩
        simp only [List.mem_cons] at hq ⊢
        tauto
      · rw [Nat.max_eq_left (Nat.le_of_not_ge h)]
        obtain ⟨q, hq, hval⟩ := ih base
        refine ⟨q, ?_, hval⟩
        simp only [List.mem_cons] at hq ⊢
        tauto

lemma takeSame_rest_gt (x : ℕ) (xs : List Point)
    (hsorted : xs.Pairwise (fun p q => p.1 ≤ q.1))
    (hlower : ∀ p ∈ xs, x ≤ p.1) :
    ∀ p ∈ (takeSame x xs).2.1, x < p.1 := by
  induction xs with
  | nil => simp [takeSame]
  | cons p ps ih =>
      have hpair := List.pairwise_cons.mp hsorted
      by_cases hp : p.1 = x
      · simp only [takeSame, if_pos hp]
        rcases hsplit : takeSame x ps with ⟨same, rest, steps⟩
        simp only [hsplit] at ih ⊢
        apply ih hpair.2
        intro q hq
        exact hlower q (by simp [hq])
      · have hxp : x < p.1 := lt_of_le_of_ne (hlower p (by simp)) (Ne.symm hp)
        simp only [takeSame, if_neg hp]
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hxp
        · exact lt_of_lt_of_le hxp (hpair.1 q hq)

theorem collapseEqual_exact (fuel : ℕ) (xs : List Point) (h : xs.length ≤ fuel)
    (hsorted : xs.Pairwise (fun p q => p.1 ≤ q.1)) :
    ((collapseEqual fuel xs).1.Pairwise (fun p q => p.1 < q.1)) ∧
    (∀ p ∈ (collapseEqual fuel xs).1, p ∈ xs) ∧
    (∀ p ∈ xs, ∃ q ∈ (collapseEqual fuel xs).1, Dominates q p) := by
  induction fuel generalizing xs with
  | zero =>
      have he : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      simp [collapseEqual]
  | succ fuel ih =>
      cases xs with
      | nil => simp [collapseEqual]
      | cons p ps =>
          have hpairs := List.pairwise_cons.mp hsorted
          rcases hsplit : takeSame p.1 ps with ⟨same, rest, compared⟩
          have hrecon : same ++ rest = ps := by
            simpa only [hsplit] using takeSame_reconstruction p.1 ps
          have hlen : same.length + rest.length = ps.length := by
            simpa [List.length_append] using congrArg List.length hrecon
          have hrest : rest.length ≤ fuel := by
            simp only [List.length_cons] at h
            omega
          have hrestSorted : rest.Pairwise (fun p q => p.1 ≤ q.1) := by
            have hall : (same ++ rest).Pairwise (fun p q => p.1 ≤ q.1) := by
              rw [hrecon]
              exact hpairs.2
            exact (List.pairwise_append.mp hall).2.1
          have hrestGT : ∀ q ∈ rest, p.1 < q.1 := by
            have hg := takeSame_rest_gt p.1 ps hpairs.2 hpairs.1
            simpa only [hsplit] using hg
          have hsameKeys : ∀ q ∈ same, q.1 = p.1 := by
            have hk := takeSame_all_keys p.1 ps
            simpa only [hsplit] using hk
          have hsubRest : ∀ q ∈ rest, q ∈ ps := by
            intro q hq
            rw [← hrecon]
            exact List.mem_append.mpr (Or.inr hq)
          have hsubSame : ∀ q ∈ same, q ∈ ps := by
            intro q hq
            rw [← hrecon]
            exact List.mem_append.mpr (Or.inl hq)
          have ht := ih rest hrest hrestSorted
          rcases htail : collapseEqual fuel rest with ⟨tail, steps⟩
          simp only [htail] at ht
          let y := same.foldl (fun best q => max best q.2) p.2
          have hheadMem : (p.1, y) ∈ p :: ps := by
            obtain ⟨q, hq, hval⟩ := foldMax_attained same p
            have hkey : q.1 = p.1 := by
              simp only [List.mem_cons] at hq
              rcases hq with rfl | hq
              · rfl
              · exact hsameKeys q hq
            have hqeq : (p.1, y) = q := Prod.ext hkey.symm (by simpa [y] using hval.symm)
            rw [hqeq]
            simp only [List.mem_cons] at hq ⊢
            rcases hq with rfl | hq
            · exact Or.inl rfl
            · exact Or.inr (hsubSame q hq)
          have hheadDom : ∀ q ∈ p :: same, Dominates (p.1, y) q := by
            intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with heq | hq
            · subst q
              exact ⟨Nat.le_refl _, foldMax_base_le same p.2⟩
            · exact ⟨Nat.le_of_eq (hsameKeys q hq), foldMax_mem_le same p.2 q hq⟩
          simp only [collapseEqual, hsplit, htail]
          change ((p.1, y) :: tail).Pairwise (fun p q => p.1 < q.1) ∧ _ ∧ _
          refine ⟨?_, ?_, ?_⟩
          · apply List.pairwise_cons.mpr
            refine ⟨?_, ht.1⟩
            intro q hq
            exact hrestGT q (ht.2.1 q hq)
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact hheadMem
            · exact List.mem_cons_of_mem _ (hsubRest q (ht.2.1 q hq))
          · intro q hq
            simp only [List.mem_cons] at hq
            rcases hq with heq | hq
            · subst q
              exact ⟨(p.1, y), by simp [y], hheadDom p (by simp)⟩
            · rw [← hrecon] at hq
              rcases List.mem_append.mp hq with hq | hq
              · exact ⟨(p.1, y), by simp [y], hheadDom q (by simp [hq])⟩
              · obtain ⟨r, hr, hd⟩ := ht.2.2 q hq
                exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

end CompatibleIntervalTwoResourceFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

lemma pairwise_members_ordered (xs : List Point)
    (h : xs.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2))
    (p q : Point) (hp : p ∈ xs) (hq : q ∈ xs) (hpq : p ≠ q) :
    (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2) := by
  obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, hqj⟩ := List.getElem_of_mem hq
  have hne : i ≠ j := by
    intro heq
    subst j
    exact hpq (hpi.symm.trans hqj)
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · left
    have hrel := List.pairwise_iff_getElem.mp h i j hi hj hij
    simpa only [hpi, hqj] using hrel
  · right
    have hrel := List.pairwise_iff_getElem.mp h j i hj hi hji
    simpa only [hpi, hqj] using hrel

theorem orderedFrontier_of_pairwise (xs : List Point)
    (h : xs.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)) :
    OrderedFrontier xs := by
  refine ⟨h.imp (fun hpq => Nat.le_of_lt hpq.1), ?_, ?_⟩
  · intro p hp q hq hlt
    have hpq : p ≠ q := by
      intro heq
      subst q
      exact Nat.lt_irrefl _ hlt
    rcases pairwise_members_ordered xs h p q hp hq hpq with hforward | hbackward
    · exact hforward.2
    · omega
  · intro p hp q hq hpq
    rcases pairwise_members_ordered xs h p q hp hq hpq with hforward | hbackward
    · omega
    · omega

#print axioms orderedFrontier_of_pairwise
end CompatibleIntervalTwoResourceFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

lemma scanRecords_steps (xs : List Point) (initial : Option ℕ) :
    (scanRecords xs initial).2.2 = xs.length := by
  induction xs generalizing initial with
  | nil => simp [scanRecords]
  | cons p ps ih =>
      cases initial with
      | none => simp [scanRecords, ih]
      | some y => simp [scanRecords, ih]

lemma scanRecords_output_length_le (xs : List Point) (initial : Option ℕ) :
    (scanRecords xs initial).1.length ≤ xs.length := by
  induction xs generalizing initial with
  | nil => simp [scanRecords]
  | cons p ps ih =>
      cases initial with
      | none =>
          simp only [scanRecords]
          have h := ih (some p.2)
          simpa using Nat.succ_le_succ h
      | some y =>
          by_cases hkeep : y < p.2
          · simp only [scanRecords, hkeep, ↓reduceIte]
            have h := ih (some (max y p.2))
            simpa using Nat.succ_le_succ h
          · simp only [scanRecords, hkeep, ↓reduceIte]
            have h := ih (some (max y p.2))
            simp only [List.length_cons]
            omega

lemma scanRecords_output_subset (xs : List Point) (initial : Option ℕ) :
    (scanRecords xs initial).1 ⊆ xs := by
  induction xs generalizing initial with
  | nil => simp [scanRecords]
  | cons p ps ih =>
      cases initial with
      | none =>
          simp only [scanRecords]
          intro q hq
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hq
          · exact Or.inl rfl
          · exact Or.inr (ih (some p.2) hq)
      | some y =>
          by_cases hkeep : y < p.2
          · simp only [scanRecords, hkeep, ↓reduceIte]
            intro q hq
            simp only [List.mem_cons] at hq ⊢
            rcases hq with rfl | hq
            · exact Or.inl rfl
            · exact Or.inr (ih (some (max y p.2)) hq)
          · simp only [scanRecords, hkeep, ↓reduceIte]
            intro q hq
            exact List.mem_cons_of_mem p (ih (some (max y p.2)) hq)

lemma scanRecords_reverse_output_subset (xs : List Point) :
    (scanRecords xs.reverse none).1.reverse ⊆ xs := by
  intro q hq
  have hq' : q ∈ (scanRecords xs.reverse none).1 :=
    List.mem_reverse.mp hq
  have hs := scanRecords_output_subset xs.reverse none hq'
  exact List.mem_reverse.mp hs

lemma scanRecords_reverse_steps (xs : List Point) :
    (scanRecords xs.reverse none).2.2 = xs.length := by
  rw [scanRecords_steps]
  simp

lemma scanRecords_reverse_output_length_le (xs : List Point) :
    (scanRecords xs.reverse none).1.reverse.length ≤ xs.length := by
  have h := scanRecords_output_length_le xs.reverse none
  simpa using h

lemma scanRecords_output_above_initial (xs : List Point) (initial : Option ℕ) :
    ∀ q ∈ (scanRecords xs initial).1,
      ∀ y, initial = some y → y < q.2 := by
  induction xs generalizing initial with
  | nil => simp [scanRecords]
  | cons p ps ih =>
      cases initial with
      | none =>
          simp only [scanRecords]
          intro q hq y hnone
          cases hnone
      | some y =>
          by_cases hkeep : y < p.2
          · simp only [scanRecords, hkeep, ↓reduceIte]
            intro q hq z hz
            have hz' : z = y := (Option.some.inj hz).symm
            subst z
            simp only [List.mem_cons] at hq
            rcases hq with rfl | hq
            · exact hkeep
            · have h := ih (some (max y p.2)) q hq (max y p.2) rfl
              exact lt_of_le_of_lt (le_max_left y p.2) h
          · simp only [scanRecords, hkeep, ↓reduceIte]
            intro q hq z hz
            have hz' : z = y := (Option.some.inj hz).symm
            subst z
            have h := ih (some (max y p.2)) q hq (max y p.2) rfl
            exact lt_of_le_of_lt (le_max_left y p.2) h

lemma scanRecords_output_second_pairwise (xs : List Point) (initial : Option ℕ) :
    ((scanRecords xs initial).1).Pairwise (fun p q : Point => p.2 < q.2) := by
  induction xs generalizing initial with
  | nil => simp [scanRecords]
  | cons p ps ih =>
      cases initial with
      | none =>
          simp only [scanRecords]
          apply List.pairwise_cons.mpr
          constructor
          · intro q hq
            have h := scanRecords_output_above_initial ps (some p.2) q hq p.2 rfl
            exact h
          · exact ih (some p.2)
      | some y =>
          by_cases hkeep : y < p.2
          · simp only [scanRecords, hkeep, ↓reduceIte]
            apply List.pairwise_cons.mpr
            constructor
            · intro q hq
              have h := scanRecords_output_above_initial ps (some (max y p.2)) q hq
                (max y p.2) rfl
              exact lt_of_le_of_lt (le_max_right _ _) h
            · exact ih (some (max y p.2))
          · simp only [scanRecords, hkeep, ↓reduceIte]
            exact ih (some (max y p.2))

lemma scanRecords_cover_desc (xs : List Point) (initial : Option ℕ)
    (hdesc : xs.Pairwise (fun a b : Point => b.1 < a.1)) :
    ∀ point ∈ xs, (initial = none ∨ ∃ y, initial = some y ∧ y < point.2) →
      ∃ q ∈ (scanRecords xs initial).1, point.1 ≤ q.1 ∧ point.2 ≤ q.2 := by
  induction xs generalizing initial with
  | nil => simp
  | cons head tail ih =>
      rcases List.pairwise_cons.mp hdesc with ⟨hhead, htail⟩
      cases initial with
      | none =>
          simp only [scanRecords]
          intro point hmem _
          simp only [List.mem_cons] at hmem
          rcases hmem with heq | hmem
          · subst point
            exact ⟨head, by simp, le_rfl, le_rfl⟩
          · by_cases hsmall : point.2 ≤ head.2
            · refine ⟨head, by simp, le_of_lt (hhead point hmem), hsmall⟩
            · have hlarge : head.2 < point.2 := Nat.lt_of_not_ge hsmall
              have hcov := ih (some head.2) htail point hmem
                (Or.inr ⟨head.2, rfl, hlarge⟩)
              rcases hcov with ⟨q, hq, hx, hy⟩
              exact ⟨q, by simp [hq], hx, hy⟩
      | some initialMax =>
          by_cases hkeep : initialMax < head.2
          · simp only [scanRecords, hkeep, ↓reduceIte]
            intro point hmem hthreshold
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · subst point
              exact ⟨head, by simp, le_rfl, le_rfl⟩
            · have hpos : initialMax < point.2 := by
                rcases hthreshold with hnone | ⟨z, hz, hzlt⟩
                · cases hnone
                · have hz' : z = initialMax := (Option.some.inj hz).symm
                  simpa [hz'] using hzlt
              by_cases hsmall : point.2 ≤ head.2
              · exact ⟨head, by simp, le_of_lt (hhead point hmem), hsmall⟩
              · have hlarge : head.2 < point.2 := Nat.lt_of_not_ge hsmall
                have hcov := ih (some (max initialMax head.2)) htail point hmem
                  (Or.inr ⟨max initialMax head.2, rfl,
                    by simpa [max_eq_right (le_of_lt hkeep)] using hlarge⟩)
                rcases hcov with ⟨q, hq, hx, hy⟩
                exact ⟨q, by simp [hq], hx, hy⟩
          · simp only [scanRecords, hkeep, ↓reduceIte]
            intro point hmem hthreshold
            simp only [List.mem_cons] at hmem
            rcases hmem with heq | hmem
            · subst point
              have hpos : initialMax < head.2 := by
                rcases hthreshold with hnone | ⟨z, hz, hzlt⟩
                · cases hnone
                · have hz' : z = initialMax := (Option.some.inj hz).symm
                  simpa [hz'] using hzlt
              exact False.elim (hkeep hpos)
            · have hpos : initialMax < point.2 := by
                rcases hthreshold with hnone | ⟨z, hz, hzlt⟩
                · cases hnone
                · have hz' : z = initialMax := (Option.some.inj hz).symm
                  simpa [hz'] using hzlt
              have hcov := ih (some (max initialMax head.2)) htail point hmem
                (Or.inr ⟨max initialMax head.2, rfl,
                  by simpa [max_eq_left (le_of_not_gt hkeep)] using hpos⟩)
              rcases hcov with ⟨q, hq, hx, hy⟩
              exact ⟨q, hq, hx, hy⟩
lemma scanRecords_output_first_pairwise_desc (xs : List Point) (initial : Option ℕ)
    (hdesc : xs.Pairwise (fun a b : Point => b.1 < a.1)) :
    ((scanRecords xs initial).1).Pairwise (fun a b : Point => b.1 < a.1) := by
  induction xs generalizing initial with
  | nil => simp [scanRecords]
  | cons head tail ih =>
      rcases List.pairwise_cons.mp hdesc with ⟨hhead, htail⟩
      cases initial with
      | none =>
          simp only [scanRecords]
          apply List.pairwise_cons.mpr
          constructor
          · intro q hq
            have hsource := scanRecords_output_subset tail (some head.2) hq
            exact hhead q hsource
          · exact ih (some head.2) htail
      | some y =>
          by_cases hkeep : y < head.2
          · simp only [scanRecords, hkeep, ↓reduceIte]
            apply List.pairwise_cons.mpr
            constructor
            · intro q hq
              have hsource := scanRecords_output_subset tail (some (max y head.2)) hq
              exact hhead q hsource
            · exact ih (some (max y head.2)) htail
          · simp only [scanRecords, hkeep, ↓reduceIte]
            exact ih (some (max y head.2)) htail
lemma scanRecords_reverse_output_pairwise
    (xs : List Point)
    (hinc : xs.Pairwise (fun p q : Point => p.1 < q.1)) :
    ((scanRecords xs.reverse none).1.reverse).Pairwise
      (fun p q : Point => p.1 < q.1 ∧ q.2 < p.2) := by
  have hdesc : xs.reverse.Pairwise (fun p q : Point => q.1 < p.1) := by
    simpa [List.pairwise_reverse] using hinc
  have hfirst :=
    scanRecords_output_first_pairwise_desc xs.reverse none hdesc
  have hsecond := scanRecords_output_second_pairwise xs.reverse none
  simpa [List.pairwise_reverse] using hfirst.and hsecond

lemma scanRecords_reverse_output_covers
    (xs : List Point)
    (hinc : xs.Pairwise (fun p q : Point => p.1 < q.1)) :
    ∀ p ∈ xs, ∃ q ∈ (scanRecords xs.reverse none).1.reverse, Dominates q p := by
  have hdesc : xs.reverse.Pairwise (fun p q : Point => q.1 < p.1) := by
    simpa [List.pairwise_reverse] using hinc
  intro p hp
  have hcov := scanRecords_cover_desc xs.reverse none hdesc p
    (by simpa using hp) (Or.inl rfl)
  rcases hcov with ⟨q, hq, hx, hy⟩
  exact ⟨q, List.mem_reverse.mpr hq, ⟨hx, hy⟩⟩
end CompatibleIntervalTwoResourceFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

lemma dominates_trans (a b c : Point) (hab : Dominates a b) (hbc : Dominates b c) :
    Dominates a c :=
  ⟨Nat.le_trans hbc.1 hab.1, Nat.le_trans hbc.2 hab.2⟩

theorem frontier_of_covered_middle (source middle output : List Point)
    (hmiddle : (∀ p ∈ middle, p ∈ source) ∧
      ∀ p ∈ source, ∃ q ∈ middle, Dominates q p)
    (houtput : IsExactFrontier middle output) : IsExactFrontier source output := by
  refine ⟨houtput.1, ?_, ?_⟩
  · intro p hp
    exact hmiddle.1 p (houtput.2.1 p hp)
  · intro p hp
    obtain ⟨q, hq, hdom1⟩ := hmiddle.2 p hp
    obtain ⟨r, hr, hdom2⟩ := houtput.2.2 q hq
    exact ⟨r, hr, dominates_trans r q p hdom2 hdom1⟩

theorem total_charges_bound (l r m c k cm cc cs : ℕ)
    (hm : m = l + r) (hcm : cm ≤ l + r) (hc : c ≤ m)
    (hcc : cc ≤ 4 * m) (hcs : cs ≤ c) (hk : k ≤ c) :
    3 * l + 3 * r + cm + cc + cs + m + 2 * c + 2 * k ≤ 14 * (l + r + 1) := by
  omega

theorem frontierMerge_exact_of_scan (A B : ℕ) (w : Point) (skip table : List Point)
    (hskip : OrderedFrontier skip) (hprefix : OrderedFrontier table)
    (hscan :
      let left := (truncateCount A B skip).1
      let right := (shiftTruncateCount A B w table).1
      let merged := (mergeByFirst left right).1
      let collapsed := (collapseEqual merged.length merged).1
      IsExactFrontier collapsed (scanRecords collapsed.reverse none).1.reverse) :
    IsExactFrontier (candidates A B w skip table) (frontierMerge A B w skip table).output := by
  let left := (truncateCount A B skip).1
  let right := (shiftTruncateCount A B w table).1
  let merged := (mergeByFirst left right).1
  let collapsed := (collapseEqual merged.length merged).1
  let output := (scanRecords collapsed.reverse none).1.reverse
  have hleft : left.Pairwise (fun p q => p.1 ≤ q.1) :=
    truncateCount_ordered A B skip hskip
  have hright : right.Pairwise (fun p q => p.1 ≤ q.1) :=
    shiftTruncateCount_ordered A B w table hprefix
  have hsorted : merged.Pairwise (fun p q => p.1 ≤ q.1) :=
    mergeByFirst_ordered left right hleft hright
  have hperm : merged.Perm (left ++ right) := mergeByFirst_output_perm left right
  have hcollapse := collapseEqual_exact merged.length merged (Nat.le_refl _) hsorted
  change collapsed.Pairwise _ ∧
    (∀ p ∈ collapsed, p ∈ merged) ∧
    (∀ p ∈ merged, ∃ q ∈ collapsed, Dominates q p) at hcollapse
  have hmiddle : (∀ p ∈ collapsed, p ∈ candidates A B w skip table) ∧
      ∀ p ∈ candidates A B w skip table, ∃ q ∈ collapsed, Dominates q p := by
    constructor
    · intro p hp
      change p ∈ left ++ right
      exact (hperm.mem_iff).mp (hcollapse.2.1 p hp)
    · intro p hp
      change p ∈ left ++ right at hp
      exact hcollapse.2.2 p ((hperm.mem_iff).mpr hp)
  change IsExactFrontier collapsed output at hscan
  change IsExactFrontier (candidates A B w skip table) output
  exact frontier_of_covered_middle _ _ _ hmiddle hscan

theorem frontierMerge_cost_of_scan (A B : ℕ) (w : Point) (skip table : List Point)
    (hscan :
      let left := (truncateCount A B skip).1
      let right := (shiftTruncateCount A B w table).1
      let merged := (mergeByFirst left right).1
      let collapsed := (collapseEqual merged.length merged).1
      (scanRecords collapsed.reverse none).2.2 ≤ collapsed.length ∧
        (scanRecords collapsed.reverse none).1.length ≤ collapsed.length) :
    (frontierMerge A B w skip table).steps ≤ 14 * (skip.length + table.length + 1) := by
  rcases hleft : truncateCount A B skip with ⟨left, lcount⟩
  rcases hright : shiftTruncateCount A B w table with ⟨right, rcount⟩
  rcases hmerge : mergeByFirst left right with ⟨merged, mcount⟩
  rcases hcollapse : collapseEqual merged.length merged with ⟨collapsed, ccount⟩
  rcases hscanrec : scanRecords collapsed.reverse none with ⟨kept, maximum, scount⟩
  have hlenl : left.length = skip.length := by
    have h := truncateCount_output A B skip
    simp only [hleft] at h
    rw [h, List.length_map]
  have hlenr : right.length = table.length := by
    have h := shiftTruncateCount_output A B w table
    simp only [hright] at h
    rw [h, List.length_map]
  have hcountl : lcount = 3 * skip.length := by
    have h := truncateCount_steps A B skip
    simpa only [hleft] using h
  have hcountr : rcount = 3 * table.length := by
    have h := shiftTruncateCount_steps A B w table
    simpa only [hright] using h
  have hmlen : merged.length = skip.length + table.length := by
    have h := mergeByFirst_output_perm left right
    simp only [hmerge] at h
    simpa [List.length_append, hlenl, hlenr] using h.length_eq
  have hmcount : mcount ≤ skip.length + table.length := by
    have h := mergeByFirst_steps_le left right
    simpa only [hmerge, hlenl, hlenr] using h
  have hclen : collapsed.length ≤ merged.length := by
    have h := collapseEqual_fuel_ge_length_length merged.length merged (Nat.le_refl _)
    simpa only [hcollapse] using h
  have hccount : ccount ≤ 4 * merged.length := by
    have h := collapseEqual_fuel_ge_length_steps merged.length merged (Nat.le_refl _)
    simpa only [hcollapse] using h
  simp only [hleft, hright, hmerge, hcollapse, hscanrec] at hscan
  have hscount : scount ≤ collapsed.length := hscan.1
  have hklen : kept.length ≤ collapsed.length := hscan.2
  simp only [frontierMerge, hleft, hright, hmerge, hcollapse, hscanrec]
  rw [hcountl, hcountr]
  exact total_charges_bound skip.length table.length merged.length collapsed.length kept.length
    mcount ccount scount hmlen hmcount hclen hccount hscount hklen

#print axioms frontier_of_covered_middle
#print axioms total_charges_bound
end CompatibleIntervalTwoResourceFrontierMerge

namespace CompatibleIntervalTwoResourceFrontierMerge

theorem scanRecords_reverse_exact (xs : List Point)
    (hinc : xs.Pairwise (fun p q : Point => p.1 < q.1)) :
    IsExactFrontier xs (scanRecords xs.reverse none).1.reverse := by
  refine ⟨orderedFrontier_of_pairwise _ (scanRecords_reverse_output_pairwise xs hinc), ?_, ?_⟩
  · exact scanRecords_reverse_output_subset xs
  · exact scanRecords_reverse_output_covers xs hinc

theorem full_frontier_merge : FullClaim := by
  intro intervals current k A B skip table _ _ hskip htable
  let left := (truncateCount A B skip).1
  let right := (shiftTruncateCount A B current.weight table).1
  let merged := (mergeByFirst left right).1
  let collapsed := (collapseEqual merged.length merged).1
  have hleft : left.Pairwise (fun p q => p.1 ≤ q.1) :=
    truncateCount_ordered A B skip hskip
  have hright : right.Pairwise (fun p q => p.1 ≤ q.1) :=
    shiftTruncateCount_ordered A B current.weight table htable
  have hmerged : merged.Pairwise (fun p q => p.1 ≤ q.1) :=
    mergeByFirst_ordered left right hleft hright
  have hcollapsed : collapsed.Pairwise (fun p q => p.1 < q.1) :=
    (collapseEqual_exact merged.length merged (Nat.le_refl _) hmerged).1
  have hscan : IsExactFrontier collapsed (scanRecords collapsed.reverse none).1.reverse :=
    scanRecords_reverse_exact collapsed hcollapsed
  have hexact := frontierMerge_exact_of_scan A B current.weight skip table hskip htable hscan
  have hscanCost : (scanRecords collapsed.reverse none).2.2 ≤ collapsed.length ∧
      (scanRecords collapsed.reverse none).1.length ≤ collapsed.length := by
    constructor
    · rw [scanRecords_reverse_steps]
    · have h := scanRecords_output_length_le collapsed.reverse none
      simpa only [List.length_reverse] using h
  have hcost := frontierMerge_cost_of_scan A B current.weight skip table hscanCost
  refine ⟨hexact, ?_, ?_, hcost⟩
  · intro r s
    exact exactFrontier_represents_iff _ _ hexact r s
  · intro r s hr hs
    exact (exactFrontier_represents_iff _ _ hexact r s).trans
      (candidates_threshold_exact A B current.weight skip table r s hr hs)

end CompatibleIntervalTwoResourceFrontierMerge

theorem solution : CompatibleIntervalTwoResourceFrontierMerge.FullClaim :=
  CompatibleIntervalTwoResourceFrontierMerge.full_frontier_merge

#print axioms solution
