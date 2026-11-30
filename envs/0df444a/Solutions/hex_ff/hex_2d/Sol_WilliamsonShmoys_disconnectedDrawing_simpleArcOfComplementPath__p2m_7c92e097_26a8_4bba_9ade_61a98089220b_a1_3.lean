-- Prove2me | solution 3 for WilliamsonShmoys.disconnectedDrawing_simpleArcOfComplementPath__p2m_7c92e097_26a8_4bba_9ade_61a98089220b_a1
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:15:48.458178+00:00
-- url     : https://prove2.me/submissions/ffca7cbd-f62f-4f88-8b1a-bd0d5efe1a14

import Definitions.hex_1d.hex_d7.Def_WilliamsonShmoys_PlanarDrawingOn
import Mathlib
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

section P2MPrelude

open Set Metric Filter Topology

namespace P2MCore

variable {X : Type*} [MetricSpace X]

lemma uniform_lc [LocallyConnectedSpace X] {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b, dist a b < δ → ∃ C : Set X, IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ ball a ε := by
  have h : ∀ x : X, ∃ V : Set X, V ⊆ ball x (ε/2) ∧ IsOpen V ∧ x ∈ V ∧ IsConnected V := fun x =>
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance) x _ (ball_mem_nhds x (by linarith))
  choose V hV hVo hxV hVc using h
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (c := V) hK hVo
    (fun x _ => mem_iUnion.2 ⟨x, hxV x⟩)
  refine ⟨δ, hδ, fun a ha b hab => ?_⟩
  obtain ⟨i, hi⟩ := H a ha
  have haV : a ∈ V i := hi (mem_ball_self hδ)
  refine ⟨V i, (hVc i).isPreconnected, haV, hi (by rw [mem_ball, dist_comm]; exact hab), fun z hz => ?_⟩
  have h1 := hV i hz
  have h2 := hV i haV
  rw [mem_ball] at h1 h2 ⊢
  have := dist_triangle_right z a i
  linarith

def Chain (C : Set X) (δ : ℝ) (a b : X) : Prop :=
  ∃ (N : ℕ) (c : ℕ → X), c 0 = a ∧ (∀ i, N ≤ i → c i = b) ∧ (∀ i, c i ∈ C) ∧ ∀ i, dist (c i) (c (i+1)) < δ

lemma chain_snoc {C : Set X} {δ : ℝ} (hδ : 0 < δ) {a b b' : X} (h : Chain C δ a b) (hb' : b' ∈ C)
    (hd : dist b b' < δ) : Chain C δ a b' := by
  obtain ⟨N, c, h0, hend, hmem, hstep⟩ := h
  refine ⟨N+1, fun i => if i ≤ N then c i else b', by simp [h0], ?_, ?_, ?_⟩
  · intro i hi
    have : ¬ i ≤ N := by omega
    simp [this]
  · intro i
    dsimp only
    split
    · exact hmem i
    · exact hb'
  · intro i
    dsimp only
    by_cases h1 : i + 1 ≤ N
    · rw [if_pos (by omega : i ≤ N), if_pos h1]; exact hstep i
    · rw [if_neg h1]
      by_cases h2 : i ≤ N
      · rw [if_pos h2]
        have : i = N := by omega
        rw [this, hend N le_rfl]; exact hd
      · rw [if_neg h2]; simpa using hδ

lemma chain_of_preconnected {C : Set X} (hC : IsPreconnected C) {δ : ℝ} (hδ : 0 < δ) {a b : X}
    (ha : a ∈ C) (hb : b ∈ C) : Chain C δ a b := by
  have : PreconnectedSpace C := Subtype.preconnectedSpace hC
  let S : Set C := {z | Chain C δ a z.1}
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    refine ⟨δ, hδ, fun w hw => ?_⟩
    refine chain_snoc hδ hz w.2 ?_
    rw [mem_ball, Subtype.dist_eq, dist_comm] at hw; exact hw
  have hclosed : IsClosed S := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro z hz
    refine ⟨δ, hδ, fun w hw hwS => hz ?_⟩
    refine chain_snoc hδ hwS z.2 ?_
    rw [mem_ball, Subtype.dist_eq] at hw; exact hw
  have hne : S.Nonempty := by
    refine ⟨⟨a, ha⟩, ?_⟩
    exact ⟨0, fun _ => a, rfl, fun _ _ => rfl, fun _ => ha, fun _ => by simpa using hδ⟩
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hbS : (⟨b, hb⟩ : C) ∈ S := by rw [this]; trivial
  exact hbS

lemma small_path [LocallyConnectedSpace X] (x : X) (r : ℝ) (hr : 0 < r) (hK : IsCompact (closedBall x r)) :
    ∃ δ > 0, ∀ y, dist x y < δ → ∃ γ : ℝ → X, ContinuousOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Icc (0:ℝ) 1, dist (γ t) x ≤ r := by
  let ε : ℕ → ℝ := fun n => r/4 * (1/2)^n
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hU : ∀ n, ∃ δ > 0, δ ≤ ε n ∧ ∀ a ∈ closedBall x r, ∀ b, dist a b < δ →
      ∃ C : Set X, IsPreconnected C ∧ a ∈ C ∧ b ∈ C ∧ C ⊆ ball a (ε n) := by
    intro n
    obtain ⟨δ, hδ, H⟩ := uniform_lc hK (hε n)
    exact ⟨min δ (ε n), lt_min hδ (hε n), min_le_right _ _,
      fun a ha b hab => H a ha b (lt_of_lt_of_le hab (min_le_left _ _))⟩
  choose δ hδ hδε H using hU
  refine ⟨δ 0, hδ 0, fun y hy => ?_⟩
  -- level data: a chain with N pieces
  let P : ℕ → ℕ × (ℕ → X) → Prop := fun n q => 0 < q.1 ∧ q.2 0 = x ∧ q.2 q.1 = y ∧
      (∀ i, dist (q.2 i) x ≤ 3*r/4 - ε n * 2) ∧ ∀ i, i < q.1 → dist (q.2 i) (q.2 (i+1)) < δ n
  have hεs : ∀ n, ε (n+1) = ε n / 2 := fun n => by simp only [ε]; rw [pow_succ]; ring
  have e0 : ε 0 = r/4 := by simp [ε]
  have base : P 0 (1, fun i => if i = 0 then x else y) := by
    refine ⟨by norm_num, by simp, by simp, ?_, ?_⟩
    · intro i
      dsimp only
      rw [e0]
      split
      · rw [dist_self]; linarith
      · rw [dist_comm]; have := hδε 0; linarith
    · intro i hi
      have : i = 0 := by simp at hi; omega
      subst this; simpa using hy
  let R : ℕ → ℕ × (ℕ → X) → ℕ × (ℕ → X) → Prop := fun n q q' =>
    ∀ t ∈ Icc (0:ℝ) 1, dist (q.2 ⌊t * q.1⌋₊) (q'.2 ⌊t * q'.1⌋₊) ≤ ε n
  have step : ∀ n q, P n q → ∃ q', P (n+1) q' ∧ R n q q' := by
    rintro n ⟨N, c⟩ ⟨hN, hc0, hcN, hcb, hcs⟩
    dsimp only at hN hc0 hcN hcb hcs
    have hsub : ∀ i, ∃ (M : ℕ) (d : ℕ → X), i < N → d 0 = c i ∧ (∀ j, M ≤ j → d j = c (i+1)) ∧
        (∀ j, dist (d j) (c i) < ε n) ∧ ∀ j, dist (d j) (d (j+1)) < δ (n+1) := by
      intro i
      by_cases hi : i < N
      · have hmem : c i ∈ closedBall x r := by
          rw [mem_closedBall]; have := hcb i; have := hε n; linarith
        obtain ⟨C, hC, h1, h2, h3⟩ := H n (c i) hmem (c (i+1)) (hcs i hi)
        obtain ⟨M, d, a, b, m, s⟩ := chain_of_preconnected hC (hδ (n+1)) h1 h2
        exact ⟨M, d, fun _ => ⟨a, b, fun j => h3 (m j), s⟩⟩
      · exact ⟨0, c, fun h => absurd h hi⟩
    choose Mf d hd using hsub
    set M := (Finset.range N).sup Mf + 1 with hM
    have hMpos : 0 < M := by omega
    have hMle : ∀ i, i < N → Mf i ≤ M := by
      intro i hi
      have := Finset.le_sup (f := Mf) (Finset.mem_range.2 hi)
      omega
    let c' : ℕ → X := fun k => if k < N * M then d (k / M) (k % M) else y
    have hdiv : ∀ k, k < N * M → k / M < N := fun k hk => Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hc'b : ∀ i, dist (c' i) x ≤ 3*r/4 - ε (n+1) * 2 := by
      intro k
      rw [hεs]
      dsimp only [c']
      split
      · rename_i hk
        have h1 := (hd _ (hdiv k hk)).2.2.1 (k % M)
        have h2 := hcb (k / M)
        have := dist_triangle (d (k/M) (k%M)) (c (k/M)) x
        linarith
      · have h2 := hcb N
        rw [hcN] at h2
        have := hε n
        linarith
    refine ⟨(N*M, c'), ⟨Nat.mul_pos hN hMpos, ?_, ?_, hc'b, ?_⟩, ?_⟩
    · have : 0 < N * M := Nat.mul_pos hN hMpos
      simp only [c', if_pos this, Nat.zero_div, Nat.zero_mod]
      rw [(hd 0 hN).1, hc0]
    · simp [c']
    · intro k hk
      dsimp only at hk ⊢
      have hq := hdiv k hk
      have hnext : c' (k+1) = d (k/M) (k%M+1) := by
        have hk1 : k + 1 = k % M + 1 + M * (k / M) := by have := Nat.mod_add_div k M; omega
        have hmod := Nat.mod_lt k hMpos
        by_cases h : k % M + 1 < M
        · have e1 : (k+1) / M = k / M := by
            rw [hk1, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt h, zero_add]
          have e2 : (k+1) % M = k % M + 1 := by
            rw [hk1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
          have h3 : k + 1 < N * M := by
            have : (k+1)/M < N := by rw [e1]; exact hq
            exact (Nat.div_lt_iff_lt_mul hMpos).1 this
          simp only [c', if_pos h3, e1, e2]
        · have h' : k % M + 1 = M := by omega
          have hk2 : k + 1 = (k/M + 1) * M := by rw [hk1, h']; ring
          rw [h', (hd _ hq).2.1 M (hMle _ hq)]
          dsimp only [c']
          split
          · rename_i h3
            rw [hk2, Nat.mul_div_cancel _ hMpos, Nat.mul_mod_left]
            have : k/M + 1 < N := by
              rw [hk2] at h3; exact Nat.lt_of_mul_lt_mul_right h3
            exact (hd _ this).1
          · rename_i h3
            have : k/M + 1 = N := by
              have h4 : N * M ≤ (k/M+1) * M := by rw [← hk2]; omega
              have := Nat.le_of_mul_le_mul_right h4 hMpos
              omega
            rw [this, hcN]
      have : c' k = d (k/M) (k%M) := by simp only [c', if_pos hk]
      rw [this, hnext]
      exact (hd _ hq).2.2.2 _
    · intro t ht
      dsimp only
      have hfl : ⌊t * (N:ℝ)⌋₊ = ⌊t * ((N*M : ℕ):ℝ)⌋₊ / M := by
        rw [← Nat.floor_div_natCast]
        congr 1
        have : (M:ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      have hle : ⌊t * ((N*M : ℕ):ℝ)⌋₊ ≤ N * M := by
        apply Nat.floor_le_of_le
        exact mul_le_of_le_one_left (by positivity) ht.2
      rw [hfl]
      generalize ⌊t * ((N*M : ℕ):ℝ)⌋₊ = k at hle ⊢
      dsimp only [c']
      split
      · rename_i hk
        rw [dist_comm]
        exact ((hd _ (hdiv k hk)).2.2.1 _).le
      · have : k = N * M := by omega
        rw [this, Nat.mul_div_cancel _ hMpos, hcN, dist_self]
        exact (hε n).le
  choose nx hnxP hnxR using step
  let Q : (n : ℕ) → {q // P n q} := fun n =>
    Nat.rec (motive := fun n => {q // P n q}) ⟨_, base⟩ (fun k q => ⟨nx k q.1 q.2, hnxP k q.1 q.2⟩) n
  let g : ℕ → ℝ → X := fun n t => (Q n).1.2 ⌊t * (Q n).1.1⌋₊
  have hg : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, dist (g n t) (g (n+1) t) ≤ r/4 * (1/2)^n := by
    intro n t ht
    exact hnxR n (Q n).1 (Q n).2 t ht
  have hgb : ∀ n t, dist (g n t) x ≤ 3*r/4 := by
    intro n t
    have := (Q n).2.2.2.2.1 ⌊t * (Q n).1.1⌋₊
    have := hε n
    show dist ((Q n).1.2 _) x ≤ _
    linarith
  have hlim : ∀ t, ∃ l, t ∈ Icc (0:ℝ) 1 → Tendsto (fun n => g n t) atTop (𝓝 l) := by
    intro t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · have hcs : CauchySeq (fun n => g n t) :=
        cauchySeq_of_le_geometric (1/2) (r/4) (by norm_num) (fun n => hg n t ht)
      obtain ⟨l, _, hl⟩ := cauchySeq_tendsto_of_isComplete hK.isComplete
        (fun n => mem_closedBall.2 (le_trans (hgb n t) (by linarith))) hcs
      exact ⟨l, fun _ => hl⟩
    · exact ⟨x, fun h => absurd h ht⟩
  choose γ hγ using hlim
  have htail : ∀ n, ∀ t ∈ Icc (0:ℝ) 1, dist (g n t) (γ t) ≤ r/4 * (1/2)^n / (1 - 1/2) := by
    intro n t ht
    exact dist_le_of_le_geometric_of_tendsto (1/2) (r/4) (by norm_num) (fun n => hg n t ht) (hγ t ht) n
  have hends : ∀ n, g n 0 = x ∧ g n 1 = y := by
    intro n
    refine ⟨?_, ?_⟩
    · show (Q n).1.2 _ = x
      rw [zero_mul, Nat.floor_zero]; exact (Q n).2.2.1
    · show (Q n).1.2 _ = y
      rw [one_mul, Nat.floor_natCast]; exact (Q n).2.2.2.1
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro s hs η hη
    have : Tendsto (fun n => r/4 * (1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (r/4)
    obtain ⟨n, hn⟩ := (this.eventually_lt_const (show 0 < η/6 by linarith)).exists
    have hNpos : (0:ℝ) < (Q n).1.1 := by exact_mod_cast (Q n).2.1
    refine ⟨1/((Q n).1.1:ℝ), by positivity, fun a ha had => ?_⟩
    have key : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v → v - u < 1/((Q n).1.1:ℝ) →
        dist (g n u) (g n v) ≤ ε n := by
      intro u hu v hv huv hlt
      have h1 : ⌊u * ((Q n).1.1:ℝ)⌋₊ ≤ ⌊v * ((Q n).1.1:ℝ)⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv hNpos.le)
      have h2 : ⌊v * ((Q n).1.1:ℝ)⌋₊ ≤ ⌊u * ((Q n).1.1:ℝ)⌋₊ + 1 := by
        rw [← Nat.floor_add_one (mul_nonneg hu.1 hNpos.le)]
        apply Nat.floor_le_floor
        have := (lt_div_iff₀ hNpos).1 hlt
        nlinarith
      have h3 : ⌊v * ((Q n).1.1:ℝ)⌋₊ ≤ (Q n).1.1 :=
        Nat.floor_le_of_le (mul_le_of_le_one_left hNpos.le hv.2)
      show dist ((Q n).1.2 _) ((Q n).1.2 _) ≤ ε n
      rcases eq_or_lt_of_le h1 with e | e
      · rw [← e, dist_self]; exact (hε n).le
      · have e' : ⌊v * ((Q n).1.1:ℝ)⌋₊ = ⌊u * ((Q n).1.1:ℝ)⌋₊ + 1 := by omega
        rw [e']
        have := (Q n).2.2.2.2.2 ⌊u * ((Q n).1.1:ℝ)⌋₊ (by omega)
        have := hδε n
        linarith
    have hmid : dist (g n a) (g n s) ≤ ε n := by
      rw [Real.dist_eq, abs_lt] at had
      rcases le_total a s with h | h
      · exact key a ha s hs h (by linarith)
      · rw [dist_comm]; exact key s hs a ha h (by linarith)
    have t1 := htail n a ha
    have t2 := htail n s hs
    rw [dist_comm] at t1
    have := dist_triangle4 (γ a) (g n a) (g n s) (γ s)
    have e : r/4 * (1/2:ℝ)^n / (1 - 1/2) = 2 * ε n := by simp only [ε]; ring
    rw [e] at t1 t2
    have : ε n < η/6 := hn
    linarith
  · have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    refine tendsto_nhds_unique (hγ 0 h0) ?_
    simp only [(hends _).1]; exact tendsto_const_nhds
  · have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    refine tendsto_nhds_unique (hγ 1 h1) ?_
    simp only [(hends _).2]; exact tendsto_const_nhds
  · intro t ht
    refine le_of_tendsto ((hγ t ht).dist tendsto_const_nhds) (Eventually.of_forall fun n => ?_)
    have := hgb n t; linarith

end P2MCore

open Set Metric Filter Topology

namespace P2MCore

variable {X : Type*} [MetricSpace X]

def Adm (γ : ℝ → X) (A : Set ℝ) : Prop :=
  IsClosed A ∧ A ⊆ Icc 0 1 ∧ (0:ℝ) ∈ A ∧ (1:ℝ) ∈ A ∧
    ∀ s ∈ A, ∀ t ∈ A, s < t → Disjoint (Ioo s t) A → γ s = γ t

lemma exists_minimal_adm (γ : ℝ → X) (hγ : ContinuousOn γ (Icc 0 1)) : ∃ A, Minimal (Adm γ) A := by
  have base : Adm γ (Icc 0 1) := by
    refine ⟨isClosed_Icc, subset_rfl, by simp, by simp, fun s hs t ht hst hd => ?_⟩
    exfalso
    have hm : (s+t)/2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
    exact disjoint_left.1 hd hm ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have : ∃ m, Minimal (· ∈ {A | Adm γ A}) m := by
    refine zorn_superset _ fun c hc hchain => ?_
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Icc 0 1, base, by simp⟩
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun A hA => (hc hA).1, ?_, ?_, ?_, ?_⟩, fun s hs => sInter_subset_of_mem hs⟩
    · obtain ⟨A, hA⟩ := hne
      exact (sInter_subset_of_mem hA).trans (hc hA).2.1
    · exact mem_sInter.2 fun A hA => (hc hA).2.2.1
    · exact mem_sInter.2 fun A hA => (hc hA).2.2.2.1
    intro s hs t ht hst hd
    have hsI : s ∈ Icc (0:ℝ) 1 := by
      obtain ⟨A, hA⟩ := hne
      exact (hc hA).2.1 (hs A hA)
    have htI : t ∈ Icc (0:ℝ) 1 := by
      obtain ⟨A, hA⟩ := hne
      exact (hc hA).2.1 (ht A hA)
    refine eq_of_forall_dist_le fun η hη => ?_
    obtain ⟨ρ1, hρ1, H1⟩ := Metric.continuousOn_iff.1 hγ s hsI (η/2) (by linarith)
    obtain ⟨ρ2, hρ2, H2⟩ := Metric.continuousOn_iff.1 hγ t htI (η/2) (by linarith)
    set e := min (min ρ1 ρ2) ((t - s)/3) with he
    have hepos : 0 < e := lt_min (lt_min hρ1 hρ2) (by linarith)
    have he1 : e ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
    have he2 : e ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
    have he3 : e ≤ (t-s)/3 := min_le_right _ _
    have hcomp : ∃ A ∈ c, Disjoint (Icc (s+e/2) (t-e/2)) A := by
      by_contra hcon
      push Not at hcon
      have : Nonempty c := hne.to_subtype
      have : (⋂ A : c, Icc (s+e/2) (t-e/2) ∩ A.1).Nonempty := by
        refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
        · intro A B
          rcases hchain.total A.2 B.2 with h | h
          · exact ⟨A, subset_rfl, inter_subset_inter_right _ h⟩
          · exact ⟨B, inter_subset_inter_right _ h, subset_rfl⟩
        · intro A
          exact not_disjoint_iff_nonempty_inter.1 (hcon A.1 A.2)
        · intro A
          exact isCompact_Icc.inter_right (hc A.2).1
        · intro A
          exact isClosed_Icc.inter (hc A.2).1
      obtain ⟨z, hz⟩ := this
      rw [mem_iInter] at hz
      obtain ⟨A0, hA0⟩ := hne
      have hzI : z ∈ Ioo s t := by
        have := (hz ⟨A0, hA0⟩).1
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      exact disjoint_left.1 hd hzI (mem_sInter.2 fun A hA => (hz ⟨A, hA⟩).2)
    obtain ⟨A, hA, hdis⟩ := hcomp
    have hAadm := hc hA
    have hsA : s ∈ A := hs A hA
    have htA : t ∈ A := ht A hA
    have hcl1 : IsCompact (A ∩ Icc s (s+e/2)) := isCompact_Icc.inter_left hAadm.1
    have hcl2 : IsCompact (A ∩ Icc (t-e/2) t) := isCompact_Icc.inter_left hAadm.1
    obtain ⟨s', hs'm, hs'g⟩ := hcl1.exists_isGreatest ⟨s, hsA, le_rfl, by linarith⟩
    obtain ⟨t', ht'm, ht'g⟩ := hcl2.exists_isLeast ⟨t, htA, by linarith, le_rfl⟩
    have hst' : s' < t' := by linarith [hs'm.2.2, ht'm.2.1]
    have hgap : Disjoint (Ioo s' t') A := by
      rw [disjoint_left]
      intro z hz hzA
      rcases lt_or_ge z (s+e/2) with h | h
      · have := hs'g ⟨hzA, by linarith [hz.1, hs'm.2.1], h.le⟩
        linarith [hz.1]
      rcases le_or_gt z (t-e/2) with h' | h'
      · exact disjoint_left.1 hdis ⟨h, h'⟩ hzA
      · have := ht'g ⟨hzA, h'.le, by linarith [hz.2, ht'm.2.2]⟩
        linarith [hz.2]
    have heq := hAadm.2.2.2.2 s' hs'm.1 t' ht'm.1 hst' hgap
    have a1 : dist (γ s') (γ s) < η/2 := by
      refine H1 s' (hAadm.2.1 hs'm.1) ?_
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs'm.2.1, hs'm.2.2]
    have a2 : dist (γ t') (γ t) < η/2 := by
      refine H2 t' (hAadm.2.1 ht'm.1) ?_
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht'm.2.1, ht'm.2.2]
    have := dist_triangle (γ s) (γ s') (γ t)
    rw [dist_comm (γ s) (γ s'), heq] at this
    rw [heq] at a1
    rw [dist_comm (γ t') (γ s)] at a1
    linarith [dist_comm (γ s) (γ t'), dist_triangle (γ s) (γ t') (γ t)]
  exact this

theorem arc (γ : ℝ → X) (hγ : ContinuousOn γ (Icc 0 1)) (hne : γ 0 ≠ γ 1) :
    ∃ φ : ℝ → X, ContinuousOn φ (Icc 0 1) ∧ InjOn φ (Icc 0 1) ∧ φ 0 = γ 0 ∧ φ 1 = γ 1 ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, φ t = γ s := by
  obtain ⟨A, hAm⟩ := exists_minimal_adm γ hγ
  obtain ⟨hAc, hAI, h0A, h1A, hgapA⟩ := hAm.1
  -- left and right neighbours in A
  have hL : ∀ t ∈ Icc (0:ℝ) 1, ∃ a ∈ A, a ≤ t ∧ ∀ z ∈ A, z ≤ t → z ≤ a := by
    intro t ht
    have : IsCompact (A ∩ Icc 0 t) := isCompact_Icc.inter_left hAc
    obtain ⟨a, ham, hag⟩ := this.exists_isGreatest ⟨0, h0A, le_rfl, ht.1⟩
    exact ⟨a, ham.1, ham.2.2, fun z hz hzt => hag ⟨hz, (hAI hz).1, hzt⟩⟩
  have hR : ∀ t ∈ Icc (0:ℝ) 1, ∃ b ∈ A, t ≤ b ∧ ∀ z ∈ A, t ≤ z → b ≤ z := by
    intro t ht
    have : IsCompact (A ∩ Icc t 1) := isCompact_Icc.inter_left hAc
    obtain ⟨b, hbm, hbg⟩ := this.exists_isLeast ⟨1, h1A, ht.2, le_rfl⟩
    exact ⟨b, hbm.1, hbm.2.1, fun z hz hzt => hbg ⟨hz, hzt, (hAI hz).2⟩⟩
  choose! L hLA hLle hLmax using hL
  choose! R hRA hRle hRmin using hR
  let g : ℝ → X := fun t => γ (L t)
  have hLmem : ∀ a ∈ A, L a = a := fun a ha =>
    le_antisymm (hLle a (hAI ha)) (hLmax a (hAI ha) a ha le_rfl)
  have hRmem : ∀ a ∈ A, R a = a := fun a ha =>
    le_antisymm (hRmin a (hAI ha) a ha le_rfl) (hRle a (hAI ha))
  have hLR : ∀ t ∈ Icc (0:ℝ) 1, γ (L t) = γ (R t) := by
    intro t ht
    by_cases htA : t ∈ A
    · rw [hLmem t htA, hRmem t htA]
    have h1 : L t < t := lt_of_le_of_ne (hLle t ht) (fun h => htA (h ▸ hLA t ht))
    have h2 : t < R t := lt_of_le_of_ne (hRle t ht) (fun h => htA (h ▸ hRA t ht))
    refine hgapA _ (hLA t ht) _ (hRA t ht) (h1.trans h2) ?_
    rw [disjoint_left]
    intro z hz hzA
    rcases le_or_gt z t with h | h
    · exact absurd (hLmax t ht z hzA h) (not_le.2 hz.1)
    · exact absurd (hRmin t ht z hzA h.le) (not_le.2 hz.2)
  have hgR : ∀ t ∈ Icc (0:ℝ) 1, g t = γ (R t) := hLR
  have gcont : ContinuousOn g (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro t ht η hη
    have huc := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hγ) η hη
    obtain ⟨ρ, hρ, H⟩ := huc
    refine ⟨ρ, hρ, fun t' ht' hd => ?_⟩
    have key : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ∈ Icc (0:ℝ) 1, u ≤ v → v - u < ρ → dist (g u) (g v) < η := by
      intro u hu v hv huv hlt
      by_cases hex : ∃ z ∈ A, u ≤ z ∧ z ≤ v
      · obtain ⟨z, hzA, hz1, hz2⟩ := hex
        rw [hgR u hu]
        show dist (γ (R u)) (γ (L v)) < η
        have a1 : R u ≤ v := (hRmin u hu z hzA hz1).trans hz2
        have a2 : u ≤ L v := hz1.trans (hLmax v hv z hzA hz2)
        refine H _ (hAI (hRA u hu)) _ (hAI (hLA v hv)) ?_
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hRle u hu, hLle v hv]
      · have : L u = L v := by
          refine le_antisymm (hLmax v hv _ (hLA u hu) ((hLle u hu).trans huv)) ?_
          refine hLmax u hu _ (hLA v hv) ?_
          by_contra hc
          exact hex ⟨L v, hLA v hv, (not_le.1 hc).le, hLle v hv⟩
        show dist (γ (L u)) (γ (L v)) < η
        rw [this, dist_self]; exact hη
    rw [Real.dist_eq, abs_lt] at hd
    rcases le_total t' t with h | h
    · exact key t' ht' t ht h (by linarith)
    · rw [dist_comm]; exact key t ht t' ht' h (by linarith)
  have g0 : g 0 = γ 0 := congrArg γ (hLmem 0 h0A)
  have g1 : g 1 = γ 1 := congrArg γ (hLmem 1 h1A)
  -- fibres of g are intervals
  have fib : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s < t → g s = g t → ∀ u ∈ Ioo s t, g u = g s := by
    intro s hs t ht hst heq u hu
    set a := L s with ha
    set b := R t with hb
    have haA : a ∈ A := hLA s hs
    have hbA : b ∈ A := hRA t ht
    have has : a ≤ s := hLle s hs
    have htb : t ≤ b := hRle t ht
    have hab : γ a = γ b := by
      have : g t = γ b := hgR t ht
      rw [← this, ← heq]
    have hadm : Adm γ (A \ Ioo a b) := by
      refine ⟨hAc.sdiff isOpen_Ioo, diff_subset.trans hAI, ⟨h0A, ?_⟩, ⟨h1A, ?_⟩, ?_⟩
      · intro h; exact absurd (hAI haA).1 (not_le.2 h.1)
      · intro h; exact absurd (hAI hbA).2 (not_le.2 h.2)
      intro p hp q hq hpq hd
      by_cases hov : Disjoint (Ioo p q) (Ioo a b)
      · refine hgapA p hp.1 q hq.1 hpq ?_
        rw [disjoint_left]
        intro z hz hzA
        exact disjoint_left.1 hd hz ⟨hzA, disjoint_left.1 hov hz⟩
      · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hov
        have hpa : p ≤ a := by
          rcases le_or_gt p a with h | h
          · exact h
          · exact absurd ⟨h, lt_trans hz1.1 hz2.2⟩ hp.2
        have hbq : b ≤ q := by
          rcases le_or_gt b q with h | h
          · exact h
          · exact absurd ⟨lt_trans hz2.1 hz1.2, h⟩ hq.2
        have haA' : a ∈ A \ Ioo a b := ⟨haA, fun h => lt_irrefl _ h.1⟩
        have hbA' : b ∈ A \ Ioo a b := ⟨hbA, fun h => lt_irrefl _ h.2⟩
        have hab' : a < b := by linarith
        have e1 : p = a := by
          rcases eq_or_lt_of_le hpa with h | h
          · exact h
          · exact absurd haA' (disjoint_left.1 hd ⟨h, by linarith⟩)
        have e2 : q = b := by
          rcases eq_or_lt_of_le hbq with h | h
          · exact h.symm
          · exact absurd hbA' (disjoint_left.1 hd ⟨by linarith, h⟩)
        rw [e1, e2]; exact hab
    have hmin : A ⊆ A \ Ioo a b := hAm.2 hadm diff_subset
    have huI : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1, hu.1], by linarith [ht.2, hu.2]⟩
    have hau : a < u := lt_of_le_of_lt has hu.1
    have hub : u < b := lt_of_lt_of_le hu.2 htb
    have : L u = a := by
      refine le_antisymm ?_ (hLmax u huI a haA hau.le)
      by_contra hc
      have : L u ∈ Ioo a b := ⟨not_le.1 hc, lt_of_le_of_lt (hLle u huI) hub⟩
      exact (hmin (hLA u huI)).2 this
    show γ (L u) = γ (L s)
    rw [this]
  -- a monotone function with the same fibres
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ℝ, Icc (0:ℝ) 1 ⊆ closure (range q) ∧ (∀ n, q n ∈ Icc (0:ℝ) 1) ∧
      ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ n, x < q n ∧ q n < y := by
    obtain ⟨e, he⟩ := exists_surjective_nat ℚ
    refine ⟨fun n => max 0 (min 1 (e n : ℝ)), ?_, ?_, ?_⟩
    rotate_left
    · intro n; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · intro x y hx hxy hy
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hxy
      obtain ⟨n, hn⟩ := he r
      refine ⟨n, ?_⟩
      have : max 0 (min 1 (e n : ℝ)) = r := by
        rw [hn, min_eq_right (by linarith), max_eq_right (by linarith)]
      dsimp only; rw [this]; exact ⟨hr1, hr2⟩
    · intro x hx
      rw [Metric.mem_closure_iff]
      intro η hη
      have : ∃ r : ℚ, 0 ≤ (r:ℝ) ∧ (r:ℝ) ≤ 1 ∧ dist x r < η := by
        have h1 : max 0 (x - η) < min 1 (x + η) := by
          apply max_lt <;> apply lt_min <;> linarith [hx.1, hx.2]
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1
        refine ⟨r, (le_max_left _ _).trans hr1.le, hr2.le.trans (min_le_left _ _), ?_⟩
        rw [Real.dist_eq, abs_lt]
        constructor
        · linarith [hr2.trans_le (min_le_right _ _)]
        · linarith [lt_of_le_of_lt (le_max_right _ _) hr1]
      obtain ⟨r, r0, r1, rd⟩ := this
      obtain ⟨n, hn⟩ := he r
      refine ⟨_, ⟨n, rfl⟩, ?_⟩
      dsimp only
      rw [hn, min_eq_right r1, max_eq_right r0]; exact rd
  obtain ⟨-, hqI, hqd⟩ := hq
  let K : ℕ → Set X := fun n => g '' Icc 0 (q n)
  have hKc : ∀ n, IsCompact (K n) := fun n =>
    isCompact_Icc.image_of_continuousOn (gcont.mono (Icc_subset_Icc_right (hqI n).2))
  have hKne : ∀ n, (K n).Nonempty := fun n => ⟨g 0, 0, ⟨le_rfl, (hqI n).1⟩, rfl⟩
  let d : ℕ → ℝ → ℝ := fun n u => infDist (g (projIcc (0:ℝ) 1 zero_le_one u)) (K n)
  have hgp : Continuous (fun u : ℝ => g (projIcc (0:ℝ) 1 zero_le_one u)) := by
    have : Continuous (fun u : Icc (0:ℝ) 1 => g u) := gcont.restrict
    exact this.comp continuous_projIcc
  have hdc : ∀ n, Continuous (d n) := fun n => (continuous_infDist_pt _).comp hgp
  let ψ : ℕ → ℝ → ℝ := fun n t => sSup (d n '' Icc 0 (max t 0))
  have hψc : ∀ n, Continuous (ψ n) := by
    intro n
    have : Continuous (fun t : ℝ => sSup ((fun x => d n (t * x)) '' Icc (0:ℝ) 1)) :=
      isCompact_Icc.continuous_sSup (by
        show Continuous (fun p : ℝ × ℝ => d n (p.1 * p.2))
        exact (hdc n).comp (continuous_fst.mul continuous_snd))
    have heq : ψ n = fun t => sSup ((fun x => d n (max t 0 * x)) '' Icc (0:ℝ) 1) := by
      funext t
      have : (fun x => max t 0 * x) '' Icc (0:ℝ) 1 = Icc 0 (max t 0) := by
        rcases eq_or_lt_of_le (le_max_right t 0) with h | h
        · rw [← h]
          simp
        · rw [image_mul_left_Icc h.le zero_le_one]; simp
      show sSup (d n '' Icc 0 (max t 0)) = _
      rw [← this, image_image]
    rw [heq]
    exact this.comp (continuous_id.max continuous_const)
  have hbdd : ∀ n t, BddAbove (d n '' Icc 0 (max t 0)) := fun n t =>
    (isCompact_Icc.image (hdc n)).bddAbove
  have hne' : ∀ n t, (d n '' Icc 0 (max t 0)).Nonempty := fun n t =>
    Set.Nonempty.image _ ⟨0, le_rfl, le_max_right _ _⟩
  have hψmono : ∀ n, Monotone (ψ n) := by
    intro n a b hab
    exact csSup_le_csSup (hbdd n b) (hne' n a) (image_mono (Icc_subset_Icc_right (max_le_max_right 0 hab)))
  have hψ0 : ∀ n t, 0 ≤ ψ n t := by
    intro n t
    exact le_trans infDist_nonneg (le_csSup (hbdd n t) ⟨0, ⟨le_rfl, le_max_right _ _⟩, rfl⟩)
  let w : ℕ → ℝ → ℝ := fun n t => (1/2:ℝ)^n * min 1 (ψ n t)
  have hw0 : ∀ n t, 0 ≤ w n t := fun n t => mul_nonneg (by positivity) (le_min zero_le_one (hψ0 n t))
  have hwle : ∀ n t, w n t ≤ (1/2:ℝ)^n := fun n t =>
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hsum : ∀ t, Summable (fun n => w n t) := fun t =>
    Summable.of_nonneg_of_le (fun n => hw0 n t) (fun n => hwle n t) summable_geometric_two
  let h : ℝ → ℝ := fun t => ∑' n, w n t
  have hhc : Continuous h := by
    refine continuous_tsum (fun n => ?_) summable_geometric_two (fun n t => ?_)
    · exact continuous_const.mul (continuous_const.min (hψc n))
    · rw [Real.norm_of_nonneg (hw0 n t)]; exact hwle n t
  have hwmono : ∀ n, Monotone (w n) := fun n a b hab =>
    mul_le_mul_of_nonneg_left (min_le_min_left 1 (hψmono n hab)) (by positivity)
  have hhmono : Monotone h := fun a b hab =>
    (hsum a).tsum_le_tsum (fun n => hwmono n hab) (hsum b)
  have hproj : ∀ u ∈ Icc (0:ℝ) 1, ((projIcc (0:ℝ) 1 zero_le_one u : Icc (0:ℝ) 1) : ℝ) = u := by
    intro u hu; rw [projIcc_of_mem _ hu]
  -- strictness
  have hstrict : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s < t → g s ≠ g t → h s < h t := by
    intro s hs t ht hst hne2
    have : IsCompact (Icc 0 t ∩ g ⁻¹' {g t}) := by
      have hcl : IsClosed (Icc 0 t ∩ g ⁻¹' {g t}) :=
        (gcont.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      exact isCompact_Icc.of_isClosed_subset hcl inter_subset_left
    obtain ⟨m, hmm, hml⟩ := this.exists_isLeast ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
    have hmI : m ∈ Icc (0:ℝ) 1 := ⟨hmm.1.1, hmm.1.2.trans ht.2⟩
    have hsm : s < m := by
      by_contra hc
      push Not at hc
      have hgm : g m = g t := hmm.2
      rcases eq_or_lt_of_le hc with he | hlt
      · exact hne2 (by rw [← he, hgm])
      · rcases eq_or_lt_of_le hmm.1.2 with he2 | hlt2
        · linarith
        · exact hne2 (by rw [← hgm]; exact (fib m hmI t ht hlt2 hgm s ⟨hlt, hst⟩))
    obtain ⟨n, hn1, hn2⟩ := hqd s m hs.1 hsm hmI.2
    have hnot : g t ∉ K n := by
      rintro ⟨u, hu, hgu⟩
      have := hml ⟨⟨hu.1, by linarith [hu.2, hmm.1.2]⟩, hgu⟩
      linarith [hu.2]
    have hpos : 0 < d n t := by
      show 0 < infDist (g _) (K n)
      rw [hproj t ht]
      exact ((hKc n).isClosed.notMem_iff_infDist_pos (hKne n)).1 hnot
    have hψt : 0 < ψ n t := lt_of_lt_of_le hpos
      (le_csSup (hbdd n t) ⟨t, ⟨ht.1, le_max_left _ _⟩, rfl⟩)
    have hψs : ψ n s = 0 := by
      refine le_antisymm (csSup_le (hne' n s) ?_) (hψ0 n s)
      rintro _ ⟨u, hu, rfl⟩
      rw [max_eq_left hs.1] at hu
      have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans hs.2⟩
      show infDist (g _) (K n) ≤ 0
      rw [hproj u huI]
      exact (infDist_zero_of_mem (show g u ∈ K n from ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩)).le
    refine Summable.tsum_lt_tsum (i := n) (show ∀ k, w k s ≤ w k t from fun k => hwmono k hst.le) ?_ (hsum s) (hsum t)
    show (1/2:ℝ)^n * min 1 (ψ n s) < (1/2:ℝ)^n * min 1 (ψ n t)
    rw [hψs, min_eq_right zero_le_one, mul_zero]
    exact mul_pos (by positivity) (lt_min one_pos hψt)
  have hflat : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s < t → g s = g t → h s = h t := by
    intro s hs t ht hst heq
    refine tsum_congr fun n => ?_
    show (1/2:ℝ)^n * min 1 (ψ n s) = (1/2:ℝ)^n * min 1 (ψ n t)
    have : ψ n s = ψ n t := by
      refine le_antisymm (hψmono n hst.le) (csSup_le (hne' n t) ?_)
      rintro _ ⟨u, hu, rfl⟩
      rw [max_eq_left ht.1] at hu
      rcases le_or_gt u s with hus | hsu
      · exact le_csSup (hbdd n s) ⟨u, ⟨hu.1, hus.trans (le_max_left _ _)⟩, rfl⟩
      · have huI : u ∈ Icc (0:ℝ) 1 := ⟨hu.1, hu.2.trans ht.2⟩
        have hgu : g u = g s := by
          rcases eq_or_lt_of_le hu.2 with he | hlt
          · rw [he, heq]
          · exact fib s hs t ht hst heq u ⟨hsu, hlt⟩
        have : d n u = d n s := by
          show infDist (g _) (K n) = infDist (g _) (K n)
          rw [hproj u huI, hproj s hs, hgu]
        rw [this]
        exact le_csSup (hbdd n s) ⟨s, ⟨hs.1, le_max_left _ _⟩, rfl⟩
    rw [this]
  have hiff : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, (h s = h t ↔ g s = g t) := by
    intro s hs t ht
    rcases lt_trichotomy s t with hl | rfl | hl
    · constructor
      · intro e; by_contra hc; exact (hstrict s hs t ht hl hc).ne e
      · exact hflat s hs t ht hl
    · simp
    · constructor
      · intro e; by_contra hc; exact (hstrict t ht s hs hl (Ne.symm hc)).ne e.symm
      · intro e; exact (hflat t ht s hs hl e.symm).symm
  have h01 : h 0 < h 1 := hstrict 0 (by simp) 1 (by simp) one_pos (by rw [g0, g1]; exact hne)
  have hsurj : ∀ y ∈ Icc (h 0) (h 1), ∃ t ∈ Icc (0:ℝ) 1, h t = y := by
    intro y hy
    exact intermediate_value_Icc zero_le_one hhc.continuousOn hy
  let σ : ℝ → ℝ := fun x => h 0 + x * (h 1 - h 0)
  have hσm : ∀ x ∈ Icc (0:ℝ) 1, σ x ∈ Icc (h 0) (h 1) := by
    intro x hx
    have h1 : 0 ≤ x * (h 1 - h 0) := mul_nonneg hx.1 (by linarith)
    have h2 : x * (h 1 - h 0) ≤ 1 * (h 1 - h 0) := mul_le_mul_of_nonneg_right hx.2 (by linarith)
    exact ⟨by dsimp only [σ]; linarith, by dsimp only [σ]; linarith⟩
  have hτ : ∀ x, ∃ t, x ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 ∧ h t = σ x := by
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · obtain ⟨t, ht, e⟩ := hsurj _ (hσm x hx)
      exact ⟨t, fun _ => ⟨ht, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose τ hτ using hτ
  let φ : ℝ → X := fun x => g (τ x)
  have hφval : ∀ x ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, h t = σ x → φ x = g t := by
    intro x hx t ht e
    exact (hiff _ (hτ x hx).1 t ht).1 (by rw [(hτ x hx).2, e])
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict, continuous_iff_isClosed]
    intro C hC
    have hCg : IsCompact (Icc (0:ℝ) 1 ∩ g ⁻¹' C) :=
      isCompact_Icc.of_isClosed_subset (gcont.preimage_isClosed_of_isClosed isClosed_Icc hC) inter_subset_left
    have : (Icc (0:ℝ) 1).domRestrict φ ⁻¹' C =
        (fun x : Icc (0:ℝ) 1 => σ x) ⁻¹' (h '' (Icc (0:ℝ) 1 ∩ g ⁻¹' C)) := by
      ext ⟨x, hx⟩
      constructor
      · intro hm
        exact ⟨τ x, ⟨(hτ x hx).1, hm⟩, (hτ x hx).2⟩
      · rintro ⟨t, ⟨ht, hgt⟩, e⟩
        show φ x ∈ C
        rw [hφval x hx t ht e]; exact hgt
    rw [this]
    refine (hCg.image hhc).isClosed.preimage ?_
    exact continuous_const.add (continuous_subtype_val.mul continuous_const)
  · intro x hx y hy e
    have e2 : h (τ x) = h (τ y) := (hiff _ (hτ x hx).1 _ (hτ y hy).1).2 e
    rw [(hτ x hx).2, (hτ y hy).2] at e2
    have : x * (h 1 - h 0) = y * (h 1 - h 0) := by dsimp only [σ] at e2; linarith
    exact mul_right_cancel₀ (by linarith : h 1 - h 0 ≠ 0) this
  · rw [hφval 0 (by simp) 0 (by simp) (by simp [σ]), g0]
  · rw [hφval 1 (by simp) 1 (by simp) (by simp [σ]), g1]
  · intro t ht
    have := (hτ t ht).1
    exact ⟨L (τ t), hAI (hLA _ this), rfl⟩

end P2MCore

namespace P2MCore

variable {X : Type*} [MetricSpace X]

theorem lpc [LocallyCompactSpace X] [LocallyConnectedSpace X] : LocallyPathConnectedSpace X := by
  rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
  intro x u hu hx
  obtain ⟨r1, hr1, h1⟩ := Metric.exists_isCompact_closedBall x
  obtain ⟨r2, hr2, h2⟩ := Metric.isOpen_iff.1 hu x hx
  set r := min r1 (r2/2) with hr
  have hrpos : 0 < r := lt_min hr1 (by linarith)
  have hK : IsCompact (closedBall x r) :=
    h1.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (min_le_left _ _))
  have hsub : closedBall x r ⊆ u :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith : r2/2 < r2))).trans h2
  obtain ⟨δ, hδ, H⟩ := small_path x r hrpos hK
  refine Filter.mem_of_superset (ball_mem_nhds x hδ) fun y hy => ?_
  obtain ⟨γ, hγ, h0, h1', hm⟩ := H y (by rw [dist_comm]; exact hy)
  refine JoinedIn.ofLine hγ h0 h1' ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hsub (hm t ht)

theorem pcOpen [LocallyCompactSpace X] [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U)
    (hc : IsConnected U) : IsPathConnected U := by
  have := lpc (X := X)
  exact hU.isConnected_iff_isPathConnected.1 hc

theorem pcSpace [LocallyCompactSpace X] [LocallyConnectedSpace X] [ConnectedSpace X] : PathConnectedSpace X := by
  have := lpc (X := X)
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

theorem arcJ {U : Set X} {x y : X} (h : JoinedIn U x y) (hxy : x ≠ y) :
    ∃ γ : ℝ → X, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ U := by
  obtain ⟨p, hp⟩ := h
  have h0 : p.extend 0 = x := p.extend_zero
  have h1 : p.extend 1 = y := p.extend_one
  obtain ⟨φ, a, b, c, d, e⟩ := arc p.extend p.continuous_extend.continuousOn (by rw [h0, h1]; exact hxy)
  refine ⟨φ, a, b, c.trans h0, d.trans h1, fun t ht => ?_⟩
  obtain ⟨s, _, hs⟩ := e t ht
  rw [hs]; exact hp _

theorem arcSub {s : Set X} {U : Set s} {x y : s} (h : JoinedIn U x y) (hxy : x ≠ y) :
    ∃ γ : ℝ → s, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ U := arcJ h hxy

theorem toVal {s : Set X} {a b : s} (h : JoinedIn (Set.univ : Set s) a b) (hne : a ≠ b) :
    ∃ φ : ℝ → X, ContinuousOn φ (Set.Icc 0 1) ∧ Set.InjOn φ (Set.Icc 0 1) ∧ φ 0 = a.val ∧ φ 1 = b.val ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, φ t ∈ s := by
  obtain ⟨γ, h1, h2, h3, h4, -⟩ := arcJ h hne
  refine ⟨fun t => (γ t).1, continuous_subtype_val.comp_continuousOn h1,
    fun u hu v hv e => h2 hu hv (Subtype.val_injective e), by simp only [h3], by simp only [h4],
    fun t _ => (γ t).2⟩

end P2MCore

end P2MPrelude

section P2MPlanarPrelude

open WilliamsonShmoys Set SimpleGraph

namespace P2MPlanar

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem rev_arc {α : Type*} (f : ℝ → α) :
    MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
  fun t ht => ⟨by dsimp only; linarith [ht.2], by dsimp only; linarith [ht.1]⟩

theorem comap {W : Type} [Fintype W] [LinearOrder W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    (hG : HasPlanarDrawingOn G) : HasPlanarDrawingOn H := by
  obtain ⟨p, arc, hp, he, hc⟩ := hG
  let A : W → W → ℝ → ℝ × ℝ := fun a b t => if f a < f b then arc (f a) (f b) t else arc (f b) (f a) (1-t)
  have rv : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := rev_arc (id : ℝ → ℝ)
  -- every new arc is an old arc, possibly reversed
  have key : ∀ a b, a < b → H.Adj a b → ∃ (x y : V) (σ : ℝ → ℝ), x < y ∧ G.Adj x y ∧ s(x,y) = s(f a, f b) ∧
      (∀ t, A a b t = arc x y (σ t)) ∧ ((σ = fun t => t) ∧ x = f a ∧ y = f b ∨ (σ = fun t => 1 - t) ∧ x = f b ∧ y = f a) := by
    intro a b hab h
    have hG' := hadj a b h
    have hne : f a ≠ f b := fun e => hab.ne (hf e)
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ⟨f a, f b, fun t => t, h1, hG', rfl, fun t => by simp [A, h1], Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact ⟨f b, f a, fun t => 1 - t, h1, hG'.symm, Sym2.eq_swap, fun t => by simp [A, not_lt.2 h1.le],
        Or.inr ⟨rfl, rfl, rfl⟩⟩
  refine ⟨p ∘ f, A, hp.comp hf, ?_, ?_⟩
  · intro a b hab h
    obtain ⟨x, y, σ, hxy, hxyG, -, hA, hcase⟩ := key a b hab h
    obtain ⟨c1, i1, z1, o1, v1⟩ := he x y hxy hxyG
    have hA' : A a b = fun t => arc x y (σ t) := funext hA
    rw [hA']
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨c1, i1, z1, o1, fun t ht w => v1 t ht (f w)⟩
    · refine ⟨c1.comp (continuous_const.sub continuous_id).continuousOn rv, ?_, ?_, ?_, ?_⟩
      · intro s hs t ht e
        have := i1 (rv hs) (rv ht) e
        linarith
      · simpa using o1
      · simpa using z1
      · intro t ht w
        exact v1 (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (f w)
  · intro a b x y hab hxy h1 h2 hne t ht s hs heq
    obtain ⟨a1, b1, σ, l1, g1, e1, hA, hcase⟩ := key a b hab h1
    obtain ⟨x1, y1, τ, l2, g2, e2, hB, hcase2⟩ := key x y hxy h2
    rw [hA, hB] at heq
    have hne' : (a1, b1) ≠ (x1, y1) := by
      intro e
      simp only [Prod.mk.injEq] at e
      rw [e.1, e.2] at e1
      have := e1.symm.trans e2
      rcases Sym2.eq_iff.1 this with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · exact hne (by rw [hf p1, hf p2])
      · have q1 := hf p1; have q2 := hf p2
        rw [q1, q2] at hab; exact lt_asymm hab hxy
    have hσ : σ t ∈ Icc (0:ℝ) 1 := by
      rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact ht
      · exact rv ht
    have hτ : τ s ∈ Icc (0:ℝ) 1 := by
      rcases hcase2 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact hs
      · exact rv hs
    have := hc a1 b1 x1 y1 l1 l2 g1 g2 hne' _ hσ _ hτ heq
    constructor
    · rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact this.1
      · rcases this.1 with h | h
        · right; dsimp only at h; linarith
        · left; dsimp only at h; linarith
    · rcases hcase2 with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩
      · exact this.2
      · rcases this.2 with h | h
        · right; dsimp only at h; linarith
        · left; dsimp only at h; linarith

theorem mono {G H : SimpleGraph V} (h : H ≤ G) (hG : HasPlanarDrawingOn G) : HasPlanarDrawingOn H :=
  comap id Function.injective_id (fun _ _ ha => h ha) hG

def EdgeData (H : SimpleGraph V) (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ) : Prop :=
  ∀ u v, u < v → H.Adj u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧
      Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = p u ∧
      arc u v 1 = p v ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ p w

def CrossData (H : SimpleGraph V) (arc : V → V → ℝ → ℝ × ℝ) : Prop :=
  ∀ u v x y, u < v → x < y → H.Adj u v → H.Adj x y →
      (u, v) ≠ (x, y) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ s ∈ Set.Icc (0 : ℝ) 1, arc u v t = arc x y s →
          (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1)

/-- a new curve that meets old edges only at endpoints -/
def Clean (H : SimpleGraph V) (arc : V → V → ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ∀ x y, x < y → H.Adj x y → ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1, γ t = arc x y s →
    (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1)

omit [Fintype V] in
theorem clean_of_avoid {H : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (he : EdgeData H p arc) (h0 : γ 0 = p u) (h1 : γ 1 = p v)
    (hav : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, x < y → H.Adj x y → ∀ s ∈ Set.Icc (0:ℝ) 1, γ t ≠ arc x y s) :
    Clean H arc γ := by
  intro x y hxy h t ht s hs e
  have ht' : t = 0 ∨ t = 1 := by
    rcases eq_or_lt_of_le ht.1 with h' | h'
    · exact Or.inl h'.symm
    rcases eq_or_lt_of_le ht.2 with h'' | h''
    · exact Or.inr h''
    exact absurd e (hav t ⟨h', h''⟩ x y hxy h s hs)
  refine ⟨ht', ?_⟩
  have hv : ∃ w, γ t = p w := by
    rcases ht' with rfl | rfl
    exacts [⟨u, h0⟩, ⟨v, h1⟩]
  obtain ⟨w, hw⟩ := hv
  rcases eq_or_lt_of_le hs.1 with h' | h'
  · exact Or.inl h'.symm
  rcases eq_or_lt_of_le hs.2 with h'' | h''
  · exact Or.inr h''
  exact absurd (e.symm.trans hw) ((he x y hxy h).2.2.2.2 s ⟨h', h''⟩ w)

omit [Fintype V] in
theorem ext_data {H N : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (he : EdgeData H p arc) (hc : CrossData H arc)
    (hN : ∀ x y, x < y → N.Adj x y → ¬(x = u ∧ y = v) → H.Adj x y)
    (g1 : ContinuousOn γ (Set.Icc 0 1)) (g2 : Set.InjOn γ (Set.Icc 0 1)) (g3 : γ 0 = p u) (g4 : γ 1 = p v)
    (g5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ t ≠ p w) (g6 : Clean H arc γ)
    (A : V → V → ℝ → ℝ × ℝ) (hA : ∀ x y t, A x y t = if x = u ∧ y = v then γ t else arc x y t) :
    EdgeData N p A ∧ CrossData N A := by
  have A1 : A u v = γ := funext fun t => by rw [hA]; simp
  have A2 : ∀ x y, ¬(x = u ∧ y = v) → A x y = arc x y := by
    intro x y h
    funext t
    rw [hA, if_neg h]
  constructor
  · intro x y hxy h
    by_cases e : x = u ∧ y = v
    · obtain ⟨rfl, rfl⟩ := e
      rw [A1]; exact ⟨g1, g2, g3, g4, g5⟩
    · rw [A2 x y e]; exact he x y hxy (hN x y hxy h e)
  · intro a b x y hab hxy h1 h2 hne t ht s hs heq
    by_cases e1 : a = u ∧ b = v <;> by_cases e2 : x = u ∧ y = v
    · exact absurd (by rw [e1.1, e1.2, e2.1, e2.2]) hne
    · have h2' := hN x y hxy h2 e2
      rw [A2 x y e2, e1.1, e1.2, A1] at heq
      exact g6 x y hxy h2' t ht s hs heq
    · have h1' := hN a b hab h1 e1
      rw [A2 a b e1, e2.1, e2.2, A1] at heq
      exact (g6 a b hab h1' s hs t ht heq.symm).symm
    · rw [A2 a b e1, A2 x y e2] at heq
      exact hc a b x y hab hxy (hN a b hab h1 e1) (hN x y hxy h2 e2) hne t ht s hs heq

theorem ext {H N : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (huv : u < v) (hp : Function.Injective p) (he : EdgeData H p arc) (hc : CrossData H arc) (hnot : ¬ H.Adj u v)
    (hN : ∀ x y, x < y → N.Adj x y → H.Adj x y ∨ (x = u ∧ y = v))
    (g1 : ContinuousOn γ (Set.Icc 0 1)) (g2 : Set.InjOn γ (Set.Icc 0 1)) (g3 : γ 0 = p u) (g4 : γ 1 = p v)
    (g5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ t ≠ p w) (g6 : Clean H arc γ) : HasPlanarDrawingOn N := by
  obtain ⟨a, b⟩ := ext_data (u := u) (v := v) (N := N) he hc (fun x y hxy h e => (hN x y hxy h).resolve_right e) g1 g2 g3 g4 g5 g6
    (fun x y t => if x = u ∧ y = v then γ t else arc x y t) (fun _ _ _ => rfl)
  exact ⟨p, _, hp, a, b⟩

/-- unoriented version -/
theorem ext_any {H N : SimpleGraph V} {p : V → ℝ × ℝ} {arc : V → V → ℝ → ℝ × ℝ} {γ : ℝ → ℝ × ℝ} {u v : V}
    (huv : u ≠ v) (hp : Function.Injective p) (he : EdgeData H p arc) (hc : CrossData H arc) (hnot : ¬ H.Adj u v)
    (hN : ∀ x y, N.Adj x y → H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (g1 : ContinuousOn γ (Set.Icc 0 1)) (g2 : Set.InjOn γ (Set.Icc 0 1)) (g3 : γ 0 = p u) (g4 : γ 1 = p v)
    (g5 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, γ t ≠ p w) (g6 : Clean H arc γ) : HasPlanarDrawingOn N := by
  rcases lt_or_gt_of_ne huv with h | h
  · refine ext h hp he hc hnot (fun x y hxy ha => ?_) g1 g2 g3 g4 g5 g6
    rcases hN x y ha with h1 | h1 | ⟨rfl, rfl⟩
    exacts [Or.inl h1, Or.inr h1, absurd hxy (lt_asymm h)]
  · have rv : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := rev_arc (id : ℝ → ℝ)
    refine ext (γ := fun t => γ (1-t)) h hp he hc (fun a => hnot a.symm) (fun x y hxy ha => ?_)
      (g1.comp (continuous_const.sub continuous_id).continuousOn rv) ?_ (by simpa using g4) (by simpa using g3)
      (fun t ht w => g5 (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ w) ?_
    · rcases hN x y ha with h1 | ⟨rfl, rfl⟩ | h1
      exacts [Or.inl h1, absurd hxy (lt_asymm h), Or.inr h1]
    · intro s hs t ht e
      have := g2 (rv hs) (rv ht) e
      linarith
    · intro x y hxy ha t ht s hs e
      have := g6 x y hxy ha (1-t) (rv ht) s hs e
      refine ⟨?_, this.2⟩
      rcases this.1 with h' | h'
      · right; linarith
      · left; linarith

/-- a finite maximal drawable supergraph -/
theorem maximal (K : SimpleGraph V) (hK : HasPlanarDrawingOn K) :
    ∃ L : SimpleGraph V, K ≤ L ∧ HasPlanarDrawingOn L ∧ ∀ M : SimpleGraph V, L ≤ M → HasPlanarDrawingOn M → M = L := by
  have hfin : ({M : SimpleGraph V | K ≤ M ∧ HasPlanarDrawingOn M}).Finite := Set.toFinite _
  obtain ⟨L, hL⟩ := hfin.exists_maximal ⟨K, le_rfl, hK⟩
  exact ⟨L, hL.1.1, hL.1.2, fun M h1 h2 => le_antisymm (hL.2 ⟨hL.1.1.trans h1, h2⟩ h1) h1⟩

/-- iterate a step that strictly enlarges disconnected drawable supergraphs -/
theorem iterate (K : SimpleGraph V) (hK : HasPlanarDrawingOn K)
    (step : ∀ G : SimpleGraph V, K ≤ G → HasPlanarDrawingOn G → ¬ G.Connected →
      ∃ G' : SimpleGraph V, G < G' ∧ HasPlanarDrawingOn G') :
    ∃ H : SimpleGraph V, K ≤ H ∧ H.Connected ∧ HasPlanarDrawingOn H := by
  obtain ⟨L, h1, h2, h3⟩ := maximal K hK
  refine ⟨L, h1, ?_, h2⟩
  by_contra h
  obtain ⟨G', hlt, hd⟩ := step L h1 h2 h
  exact hlt.ne (h3 G' hlt.le hd).symm

/-- edge bound from bounds on the connected components with at least three vertices -/
theorem edge_bound (M : SimpleGraph V) (hcard : 3 ≤ Fintype.card V)
    (hcomp : ∀ (s : Set V), 3 ≤ s.ncard → (M.induce s).Connected → (M.induce s).edgeSet.ncard + 6 ≤ 3 * s.ncard) :
    M.edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  classical
  let cv : V → M.ConnectedComponent := M.connectedComponentMk
  let ce : Sym2 V → M.ConnectedComponent := fun e => cv e.out.1
  let n : M.ConnectedComponent → ℕ := fun c => (Finset.univ.filter (fun v => cv v = c)).card
  let m : M.ConnectedComponent → ℕ := fun c => (M.edgeFinset.filter (fun e => ce e = c)).card
  have hn : Fintype.card V = ∑ c, n c := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hm : M.edgeSet.ncard = ∑ c, m c := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    exact Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  have hsupp : ∀ c : M.ConnectedComponent, c.supp.ncard = n c := by
    intro c
    show c.supp.ncard = (Finset.univ.filter (fun v => cv v = c)).card
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v; simp [cv]
  have hmind : ∀ c : M.ConnectedComponent, m c ≤ (M.induce c.supp).edgeSet.ncard := by
    intro c
    have : ((M.edgeFinset.filter (fun e => ce e = c) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
        Sym2.map (Subtype.val : c.supp → V) '' (M.induce c.supp).edgeSet := by
      intro e he
      rw [Finset.coe_filter] at he
      obtain ⟨he1, he2⟩ := he
      rw [mem_edgeFinset] at he1
      have hrep : s(e.out.1, e.out.2) = e := by
        have := Quot.out_eq e
        exact this
      have ha : M.Adj e.out.1 e.out.2 := by rwa [← hrep] at he1
      have m1 : e.out.1 ∈ c.supp := he2
      have m2 : e.out.2 ∈ c.supp := (c.mem_supp_congr_adj ha).1 m1
      refine ⟨s(⟨_, m1⟩, ⟨_, m2⟩), ha, ?_⟩
      rw [Sym2.map_mk]; exact hrep
    have h := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h
    exact h.trans (Set.ncard_image_le (Set.toFinite _))
  have hbig : ∀ c : M.ConnectedComponent, 3 ≤ n c → m c + 6 ≤ 3 * n c := by
    intro c h
    have := hcomp c.supp (by rw [hsupp]; exact h) c.connected_toSimpleGraph
    rw [hsupp] at this
    have := hmind c
    omega
  have hsmall : ∀ c : M.ConnectedComponent, n c < 3 → 2 * m c ≤ n c := by
    intro c h
    have h1 : m c ≤ (n c).choose 2 := by
      refine (hmind c).trans ?_
      have : Fintype.card c.supp = n c := by
        rw [← hsupp, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [← coe_edgeFinset, Set.ncard_coe_finset, ← this]
      exact card_edgeFinset_le_card_choose_two
    have : n c = 0 ∨ n c = 1 ∨ n c = 2 := by omega
    rcases this with h2 | h2 | h2 <;> rw [h2] at h1 ⊢ <;> simp [Nat.choose] at h1 ⊢ <;> omega
  have hall : ∀ c, m c ≤ 3 * n c := by
    intro c
    by_cases h : 3 ≤ n c
    · have := hbig c h; omega
    · have := hsmall c (by omega); omega
  rw [hm]
  by_cases hex : ∃ c, 3 ≤ n c
  · obtain ⟨c0, h0⟩ := hex
    have h1 := Finset.sum_erase_add Finset.univ m (Finset.mem_univ c0)
    have h2 := Finset.sum_erase_add Finset.univ n (Finset.mem_univ c0)
    have h3 : ∑ c ∈ Finset.univ.erase c0, m c ≤ 3 * ∑ c ∈ Finset.univ.erase c0, n c := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun c _ => hall c)
    have := hbig c0 h0
    omega
  · push Not at hex
    have h3 : 2 * ∑ c, m c ≤ ∑ c, n c := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun c _ => hsmall c (hex c))
    omega

end P2MPlanar

end P2MPlanarPrelude


set_option autoImplicit false

open WilliamsonShmoys
theorem _root_.solution
    {V : Type} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) (p : V → ℝ × ℝ) (arc : V → V → ℝ → ℝ × ℝ)
    (hp : Function.Injective p)
    (hEdge : ∀ u v, u < v → G.Adj u v →
      ContinuousOn (arc u v) (Set.Icc 0 1) ∧
      Set.InjOn (arc u v) (Set.Icc 0 1) ∧
      arc u v 0 = p u ∧ arc u v 1 = p v ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, arc u v t ≠ p w)
    (u v : V) (huv : u < v) (hnot : ¬ G.Reachable u v)
    (gamma : ℝ → ℝ × ℝ)
    (hcont : ContinuousOn gamma (Set.Icc 0 1))
    (hzero : gamma 0 = p u) (hone : gamma 1 = p v)
    (havoidV : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, gamma t ≠ p w)
    (havoidE : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x y, x < y → G.Adj x y →
      ∀ s ∈ Set.Icc 0 1, gamma t ≠ arc x y s) :
    ∃ delta : ℝ → ℝ × ℝ,
      ContinuousOn delta (Set.Icc 0 1) ∧
      Set.InjOn delta (Set.Icc 0 1) ∧
      delta 0 = p u ∧ delta 1 = p v ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ w, delta t ≠ p w) ∧
      (∀ x y, x < y → G.Adj x y →
        ∀ t ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1,
          delta t = arc x y s → (t = 0 ∨ t = 1) ∧ (s = 0 ∨ s = 1))  := by
  have hne : gamma 0 ≠ gamma 1 := by rw [hzero, hone]; exact fun h => huv.ne (hp h)
  obtain ⟨φ, a, b, c, d, e⟩ := P2MCore.arc gamma hcont hne
  have hint : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∃ s ∈ Set.Ioo (0:ℝ) 1, φ t = gamma s := by
    intro t ht
    have htI : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨s, hs, he⟩ := e t htI
    refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, he⟩
    · intro h
      rw [← h, ← c] at he
      exact ht.1.ne' (b htI (by simp) he)
    · intro h
      rw [h, ← d] at he
      exact ht.2.ne (b htI (by simp) he)
  have hV : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ w, φ t ≠ p w := fun t ht w => by
    obtain ⟨r, hr, e'⟩ := hint t ht
    rw [e']; exact havoidV r hr w
  have hE : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x y, x < y → G.Adj x y → ∀ s ∈ Set.Icc (0:ℝ) 1, φ t ≠ arc x y s := fun t ht x y hxy h s hs => by
    obtain ⟨r, hr, e'⟩ := hint t ht
    rw [e']; exact havoidE r hr x y hxy h s hs
  refine ⟨φ, a, b, c.trans hzero, d.trans hone, hV, ?_⟩
  exact P2MPlanar.clean_of_avoid hEdge (c.trans hzero) (d.trans hone) hE

