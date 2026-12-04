-- Prove2me | solution 1 for OnlineListLabeling.lemma7_subproblemFits
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:23:03.74316+00:00
-- url     : https://prove2.me/submissions/664a153c-30b3-4334-b7ce-dea08c0e64f4

import Theorems.hex_54.hex_c9.Thm_OnlineListLabeling_lemma5_densityWalk

open OnlineListLabeling

private theorem walkInterior (center radius δ : ℝ) (choose : Choices)
    (hr : 0 < radius) (hδ : δ ≤ 1 / 2) (hc : BoundedChoices δ choose) :
    ∀ i (path : Fin i → Bool), |zenoWalk center radius choose i path - center| < radius := by
  intro i
  induction i with
  | zero =>
      intro path
      simpa [zenoWalk] using hr
  | succ i ih =>
      intro path
      let past : Fin i → Bool := fun j => path j.castSucc
      let z := zenoWalk center radius choose i past
      let room := radius - |z - center|
      let jump := room * choose i past
      have hz : |z - center| < radius := ih past
      have hroom : 0 < room := sub_pos.mpr hz
      have hq := hc i past
      have hj : 0 ≤ jump := mul_nonneg hroom.le hq.1
      have hjlt : jump < room := by
        calc
          jump < room * 1 := mul_lt_mul_of_pos_left (by linarith [hq.2]) hroom
          _ = room := mul_one _
      have hsum : |z - center| + |jump| < radius := by
        rw [abs_of_nonneg hj]
        dsimp only [room] at hjlt
        linarith
      rw [zenoWalk]
      change |(if path (Fin.last i) then z + jump else z - jump) - center| < radius
      split_ifs
      · rw [show z + jump - center = (z - center) + jump by ring]
        exact (abs_add_le _ _).trans_lt hsum
      · rw [show z - jump - center = (z - center) + -jump by ring]
        exact (abs_add_le _ _).trans_lt (by simpa only [abs_neg] using hsum)

private theorem nodeAtCons (s : Subproblem) (k : ℕ) (l r : ZenoTree)
    (i : ℕ) (path : Fin i → Bool) (b : Bool) :
    (.branch s k l r : ZenoTree).nodeAt (i + 1) (Fin.cons b path) =
      (if b = decide (r.root.count ≤ l.root.count) then l else r).nodeAt i path := by
  simp only [ZenoTree.nodeAt, Fin.cons_zero, Fin.cons_succ]

private theorem levelNodeHasPath (t : ZenoTree) (i : ℕ) (s : Subproblem)
    (hs : s ∈ t.levelNodes i) : ∃ path, t.nodeAt i path = s := by
  induction i generalizing t with
  | zero =>
      exact ⟨fun j => Fin.elim0 j, by simpa [ZenoTree.levelNodes, ZenoTree.nodeAt, eq_comm] using hs⟩
  | succ i ih =>
      cases t with
      | leaf root => simp [ZenoTree.levelNodes] at hs
      | branch root k l r =>
          simp only [ZenoTree.levelNodes, List.mem_append] at hs
          let b := decide (r.root.count ≤ l.root.count)
          rcases hs with hl | hr
          · obtain ⟨path, hp⟩ := ih l hl
            exact ⟨Fin.cons b path, by rw [nodeAtCons, if_pos (show b = _ from rfl), hp]⟩
          · obtain ⟨path, hp⟩ := ih r hr
            have hb : (!b) ≠ b := by cases b <;> decide
            exact ⟨Fin.cons (!b) path, by rw [nodeAtCons, if_neg hb, hp]⟩

private theorem buildRoot (n : ℕ) (ε : ℝ) (priority : Priority) (fuel : ℕ)
    (s : Subproblem) : (buildZenoTree n ε priority fuel s).root = s := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      rw [buildZenoTree]
      split <;> rfl

private theorem buildNodesLevel (n : ℕ) (ε : ℝ) (priority : Priority) :
    ∀ (fuel : ℕ) (s : Subproblem) (i : ℕ) (x : Subproblem),
      x ∈ (buildZenoTree n ε priority fuel s).levelNodes i → x.level = s.level + i := by
  intro fuel
  induction fuel with
  | zero =>
      intro s i x hx
      cases i <;> simp_all [buildZenoTree, ZenoTree.levelNodes, ZenoTree.root]
  | succ fuel ih =>
      intro s i x hx
      cases i with
      | zero =>
          simp only [ZenoTree.levelNodes, buildRoot, List.mem_singleton] at hx
          simp [hx]
      | succ i =>
          rw [buildZenoTree] at hx
          split at hx
          · simp [ZenoTree.levelNodes] at hx
          · simp only [ZenoTree.levelNodes, List.mem_append] at hx
            rcases hx with hl | hr
            · have level := ih _ i x hl
              change x.level = s.level + 1 + i at level
              omega
            · have level := ih _ i x hr
              change x.level = s.level + 1 + i at level
              omega

theorem solution :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (p : Priority), n₀ ≤ n →
        0 < ε → ε < 1 → (1 + ε) * (n : ℝ) ≤ m →
          ∀ i : ℕ, ∀ s ∈ (zenoTree m n ε p).levelNodes i, s.count ≤ m / 2 ^ i := by
  obtain ⟨_, _, n₀, hn₀, hwalk⟩ := lemma5_densityWalk
  refine ⟨n₀, hn₀, ?_⟩
  intro m n ε p hn hε hε' hcapacity i s hs
  have hnpos : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (hn₀.trans hn)
  obtain ⟨δ, _, hhalf, _, choose, hc, hdensity⟩ := hwalk m n ε p hn hε hε' hcapacity
  obtain ⟨path, hpath⟩ := levelNodeHasPath (zenoTree m n ε p) i s hs
  have hlevel : s.level = i := by
    have h := buildNodesLevel n ε p (Nat.log2 m + 1) (⟨0, 0, n, 0, m⟩ : Subproblem) i s hs
    simpa using h
  have hwalkDensity := hdensity i path
  rw [hpath] at hwalkDensity
  have hbound : s.density n ≤ 1 + ε / 2 := by
    rw [hwalkDensity]
    have hroom := walkInterior 1 (ε / 2) δ choose (by positivity) hhalf hc i path
    linarith [(abs_lt.mp hroom).2]
  rw [Subproblem.density, hlevel] at hbound
  have hden : 0 < (n : ℝ) / 2 ^ i := by positivity
  have hpow : 0 < (2 : ℝ) ^ i := by positivity
  have hcount := (div_le_iff₀ hden).1 hbound
  rw [← mul_div_assoc] at hcount
  have hscaled : (s.count : ℝ) * 2 ^ i ≤ (1 + ε / 2) * (n : ℝ) :=
    (le_div_iff₀ hpow).1 hcount
  have hgrowth : (1 + ε / 2) * (n : ℝ) ≤ (1 + ε) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hinteger : s.count * 2 ^ i ≤ m := by
    exact_mod_cast (hscaled.trans hgrowth).trans hcapacity
  exact (Nat.le_div_iff_mul_le (by positivity)).2 hinteger
