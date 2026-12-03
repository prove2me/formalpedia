-- Prove2me | solution 1 for DiestelGraphTheory.linkedIn_of_isOpen_isPreconnected
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T22:55:59.243153+00:00
-- url     : https://prove2.me/submissions/2de31995-1860-411e-b779-7040c75e436e

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc

open Set DiestelGraphTheory

set_option maxHeartbeats 4000000

private abbrev Point := ℝ × ℝ

private def Chain (O : Set Point) (a b : Point) (n : Nat) : Prop :=
  ∃ v : Nat → Point, v 0 = a ∧ v n = b ∧
    ∀ i < n, segment ℝ (v i) (v (i + 1)) ⊆ O

private theorem chain_extend {O : Set Point} {a b c : Point} {n : Nat}
    (h : Chain O a b n) (hbc : segment ℝ b c ⊆ O) : Chain O a c (n + 1) := by
  obtain ⟨v, hv0, hvn, hv⟩ := h
  refine ⟨fun k => if k ≤ n then v k else c, by simpa, by simp, ?_⟩
  intro k hk
  by_cases h : k = n
  · subst k
    simpa [hvn] using hbc
  · have hlt : k < n := by omega
    change segment ℝ (if k ≤ n then v k else c) (if k + 1 ≤ n then v (k + 1) else c) ⊆ O
    rw [if_pos (show k ≤ n by omega), if_pos (show k + 1 ≤ n by omega)]
    exact hv k hlt

private theorem chain_exists {O : Set Point} (hO : IsOpen O) (hC : IsPreconnected O)
    {a b : Point} (ha : a ∈ O) (hb : b ∈ O) : ∃ n, Chain O a b n := by
  letI : PreconnectedSpace O := Subtype.preconnectedSpace hC
  let S : Set O := {z | ∃ n, Chain O a z.val n}
  have hball (z : O) : ∃ r > 0, Metric.ball z.val r ⊆ O := Metric.isOpen_iff.mp hO z.val z.property
  have hopen : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    intro z hz
    obtain ⟨r, hr, hs⟩ := hball z
    refine ⟨r, hr, fun w hw => ?_⟩
    obtain ⟨n, hn⟩ := hz
    have hw' : w.val ∈ Metric.ball z.val r := hw
    exact ⟨n + 1, chain_extend hn (((convex_ball z.val r).segment_subset (Metric.mem_ball_self hr) hw') |>.trans hs)⟩
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    obtain ⟨r, hr, hs⟩ := hball z
    refine ⟨r, hr, fun w hw hwS => hz ?_⟩
    obtain ⟨n, hn⟩ := hwS
    have hw' : w.val ∈ Metric.ball z.val r := hw
    exact ⟨n + 1, chain_extend hn (((convex_ball z.val r).segment_subset hw' (Metric.mem_ball_self hr)) |>.trans hs)⟩
  have hne : S.Nonempty := ⟨⟨a, ha⟩, 0, fun _ => a, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hbS : (⟨b, hb⟩ : O) ∈ S := by rw [hall]; trivial
  exact hbS

private theorem replace_chain_section {O : Set Point} (v w : Nat → Point)
    {n i j m : Nat} (hij : i ≤ j) (hjn : j ≤ n)
    (hv : ∀ k < n, segment ℝ (v k) (v (k + 1)) ⊆ O)
    (hw : ∀ k < m, segment ℝ (w k) (w (k + 1)) ⊆ O)
    (h0 : w 0 = v i) (hm : w m = v j) :
    Chain O (v 0) (v n) (i + m + (n - j)) := by
  let u (k : Nat) :=
    if k ≤ i then v k else if k ≤ i + m then w (k - i) else v (j + (k - (i + m)))
  have hfirst (k : Nat) (hk : k ≤ i) : u k = v k := if_pos hk
  have hmiddle (k : Nat) (hk : i ≤ k) (hk' : k ≤ i + m) : u k = w (k - i) := by
    by_cases heq : k = i
    · subst k
      simp [u, h0]
    · simp [u, show ¬ k ≤ i by omega, hk']
  have hlast (k : Nat) (hk : i + m ≤ k) : u k = v (j + (k - (i + m))) := by
    by_cases heq : k = i + m
    · rw [heq, hmiddle _ (by omega) le_rfl]
      simpa using hm
    · simp [u, show ¬ k ≤ i by omega, show ¬ k ≤ i + m by omega]
  refine ⟨u, hfirst 0 (by omega), ?_, ?_⟩
  · rw [hlast _ (by omega)]
    congr 1
    omega
  · intro k hk
    by_cases hki : k < i
    · rw [hfirst _ (by omega), hfirst _ (by omega)]
      exact hv k (by omega)
    · by_cases hkm : k < i + m
      · rw [hmiddle _ (by omega) (by omega), hmiddle _ (by omega) (by omega)]
        have hidx : k + 1 - i = k - i + 1 := by omega
        rw [hidx]
        exact hw (k - i) (by omega)
      · rw [hlast _ (by omega), hlast _ (by omega)]
        have hidx : j + (k + 1 - (i + m)) = j + (k - (i + m)) + 1 := by omega
        rw [hidx]
        exact hv (j + (k - (i + m))) (by omega)

private theorem adjacent_shortcut {O : Set Point} {a b c z : Point}
    (h₁ : segment ℝ a b ⊆ O) (h₂ : segment ℝ b c ⊆ O)
    (hz₁ : z ∈ segment ℝ a b) (hz₂ : z ∈ segment ℝ b c) (hz : z ≠ b) :
    segment ℝ a c ⊆ O := by
  rw [segment_symm, segment_eq_image'] at hz₁
  rw [segment_eq_image'] at hz₂
  obtain ⟨s, hs, hsz⟩ := hz₁
  obtain ⟨t, ht, htz⟩ := hz₂
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm fun h => hz (by simpa [h] using hsz.symm))
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm fun h => hz (by simpa [h] using htz.symm))
  have he : s • (a - b) = t • (c - b) := add_left_cancel (hsz.trans htz.symm)
  have along (u v : Point) (d e : ℝ) (hd : 0 < d) (he0 : 0 ≤ e) (hed : e ≤ d)
      (hde : d • (u - b) = e • (v - b)) : u ∈ segment ℝ b v := by
    rw [segment_eq_image']
    refine ⟨e / d, ⟨div_nonneg he0 hd.le, (div_le_one hd).mpr hed⟩, ?_⟩
    have hsub : u - b = (e / d) • (v - b) := calc
      _ = d⁻¹ • (d • (u - b)) := by rw [smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      _ = _ := by rw [hde, smul_smul, div_eq_mul_inv, mul_comm]
    change b + (e / d) • (v - b) = u
    rw [← hsub]
    abel
  rcases le_total s t with h | h
  · exact ((convex_segment b a).segment_subset (right_mem_segment ℝ b a)
      (along c a t s ht0 hs.1 h he.symm)).trans (by rwa [segment_symm])
  · exact ((convex_segment b c).segment_subset (along a c s t hs0 ht.1 h he)
      (right_mem_segment ℝ b c)).trans h₂

private theorem no_crossing {O : Set Point} (v : Nat → Point) {n : Nat}
    (hv : ∀ k < n, segment ℝ (v k) (v (k + 1)) ⊆ O)
    (minimal : ∀ m < n, ¬ Chain O (v 0) (v n) m) :
    (∀ i < n, v i ≠ v (i + 1)) ∧
      ∀ i j, i < j → j < n → ∀ z ∈ segment ℝ (v i) (v (i + 1)),
        z ∈ segment ℝ (v j) (v (j + 1)) → j = i + 1 ∧ z = v j := by
  constructor
  · intro i hi heq
    have h := replace_chain_section v (fun _ => v i) (m := 0)
      (show i ≤ i + 1 by omega) (show i + 1 ≤ n by omega) hv
      (fun _ hm => (Nat.not_lt_zero _ hm).elim) rfl heq
    exact minimal _ (by omega) h
  · intro i j hij hj z hzi hzj
    by_cases hadj : j = i + 1
    · subst j
      refine ⟨rfl, ?_⟩
      by_contra hz
      have hs := adjacent_shortcut (hv i (by omega)) (hv (i + 1) hj) hzi hzj hz
      let w := fun k => if k = 0 then v i else v (i + 2)
      have hw : ∀ k < 1, segment ℝ (w k) (w (k + 1)) ⊆ O := by
        intro k hk
        have hzero : k = 0 := by omega
        simpa [w, hzero] using hs
      have h := replace_chain_section v w (show i ≤ i + 2 by omega)
        (show i + 2 ≤ n by omega) hv hw rfl rfl
      exact minimal _ (by omega) h
    · exfalso
      let w := fun k => if k = 0 then v i else if k = 1 then z else v (j + 1)
      have hw : ∀ k < 2, segment ℝ (w k) (w (k + 1)) ⊆ O := by
        intro k hk
        have hleft := ((convex_segment (v i) (v (i + 1))).segment_subset
          (left_mem_segment ℝ _ _) hzi).trans (hv i (by omega))
        have hright := ((convex_segment (v j) (v (j + 1))).segment_subset
          hzj (right_mem_segment ℝ _ _)).trans (hv j hj)
        have hk' : k = 0 ∨ k = 1 := by omega
        rcases hk' with rfl | rfl
        · simpa [w] using hleft
        · simpa [w] using hright
      have h := replace_chain_section v w (show i ≤ j + 1 by omega)
        (show j + 1 ≤ n by omega) hv hw rfl rfl
      exact minimal _ (by omega) h

private theorem trans_injective {a b c : Point} (p : Path a b) (q : Path b c)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (hmeet : ∀ z ∈ range p, z ∈ range q → z = b) : Function.Injective (p.trans q) := by
  intro x y h
  rw [Path.trans_apply, Path.trans_apply] at h
  apply Subtype.ext
  split_ifs at h with hx hy
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hp h)
    change 2 * (x : ℝ) = 2 * (y : ℝ) at hh
    linarith
  · have hb := hmeet _ ⟨_, rfl⟩ ⟨_, h.symm⟩
    have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq (h.symm.trans (hb.trans q.source.symm)))
    change 2 * (y : ℝ) - 1 = 0 at hh
    linarith
  · have hb := hmeet _ ⟨_, rfl⟩ ⟨_, h⟩
    have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq (h.trans (hb.trans q.source.symm)))
    change 2 * (x : ℝ) - 1 = 0 at hh
    linarith
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) (hq h)
    change 2 * (x : ℝ) - 1 = 2 * (y : ℝ) - 1 at hh
    linarith

private theorem segment_injective {a b : Point} (h : a ≠ b) :
    Function.Injective (Path.segment a b) :=
  fun _ _ h' => Subtype.ext (AffineMap.lineMap_injective ℝ h h')

private theorem path_from_simple_chain (v : Nat → Point) (n : Nat) (hn : 0 < n)
    (hstep : ∀ i < n, v i ≠ v (i + 1))
    (hsimple : ∀ i j, i < j → j < n → ∀ z ∈ segment ℝ (v i) (v (i + 1)),
      z ∈ segment ℝ (v j) (v (j + 1)) → j = i + 1 ∧ z = v j) :
    ∃ p : Path (v 0) (v n), Function.Injective p ∧
      ∀ z, z ∈ range p ↔ ∃ i < n, z ∈ segment ℝ (v i) (v (i + 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hzero : n = 0
    · subst n
      refine ⟨Path.segment _ _, segment_injective (hstep 0 (by omega)), fun z => ?_⟩
      rw [Path.range_segment]
      exact ⟨fun hz => ⟨0, by omega, hz⟩, fun ⟨i, hi, hz⟩ => by
        have hi' : i = 0 := by omega
        simpa [hi'] using hz⟩
    · obtain ⟨p, hp, hrange⟩ := ih (by omega)
        (fun i hi => hstep i (by omega))
        (fun i j hij hj z hz₁ hz₂ => hsimple i j hij (by omega) z hz₁ hz₂)
      let q := Path.segment (v n) (v (n + 1))
      have hq := segment_injective (hstep n (by omega))
      have hqrange : range q = segment ℝ (v n) (v (n + 1)) := Path.range_segment _ _
      refine ⟨p.trans q, trans_injective p q hp hq ?_, ?_⟩
      · intro z hz hz'
        obtain ⟨i, hi, hzi⟩ := (hrange z).mp hz
        rw [hqrange] at hz'
        exact (hsimple i n hi (by omega) z hzi hz').2
      · intro z
        rw [Path.trans_range, Set.mem_union, hrange, hqrange]
        constructor
        · rintro (⟨i, hi, hz⟩ | hz)
          · exact ⟨i, by omega, hz⟩
          · exact ⟨n, by omega, hz⟩
        · rintro ⟨i, hi, hz⟩
          by_cases h : i = n
          · exact Or.inr (by simpa [h] using hz)
          · exact Or.inl ⟨i, by omega, hz⟩

theorem solution (O : Set Point) (hO : IsOpen O) (hC : IsPreconnected O)
    (a b : Point) (ha : a ∈ O) (hb : b ∈ O) : LinkedIn O a b := by
  classical
  by_cases hab : a = b
  · exact Or.inl hab
  let existence := chain_exists hO hC ha hb
  let n := Nat.find existence
  obtain ⟨v, h0, hn, hv⟩ := Nat.find_spec existence
  change v n = b at hn
  have hnpos : 0 < n := by
    by_contra h
    have hz : n = 0 := by omega
    exact hab (h0.symm.trans (hz ▸ hn))
  have minimal (m : Nat) (hm : m < n) : ¬ Chain O (v 0) (v n) m := by
    rw [h0, hn]
    exact Nat.find_min existence hm
  obtain ⟨hd, hs⟩ := no_crossing v hv minimal
  obtain ⟨p, hp, hr⟩ := path_from_simple_chain v n hnpos hd hs
  refine Or.inr ⟨range p, ⟨?_, p, (p.continuous.isClosedEmbedding hp).isEmbedding, rfl,
    p.source.trans h0, p.target.trans hn⟩, ?_⟩
  · refine ⟨n, fun i => segment ℝ (v i) (v ((i : Nat) + 1)), ?_, ?_⟩
    · intro i
      refine ⟨v i, v ((i : Nat) + 1), hd i i.isLt, ?_⟩
      change segment ℝ (v i) (v ((i : Nat) + 1)) = _
      rw [segment_eq_image']
      ext z
      exact ⟨fun ⟨t, ht, hz⟩ => ⟨t, ht.1, ht.2, hz.symm⟩,
        fun ⟨t, h₀, h₁, hz⟩ => ⟨t, ⟨h₀, h₁⟩, hz.symm⟩⟩
    · ext z
      exact (hr z).trans ⟨fun ⟨i, hi, hz⟩ => Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hz⟩,
        fun hz => by
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact ⟨i, i.isLt, hi⟩⟩
  · intro z hz
    obtain ⟨i, hi, hzi⟩ := (hr z).mp hz
    exact hv i hi hzi
