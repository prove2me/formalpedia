-- Prove2me | solution 1 for ThermalMPSChain.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:04:48.568798+00:00
-- url     : https://prove2.me/submissions/da9b9107-7c92-41b4-a8a4-e44b9bf16901

import Mathlib
import Definitions.hex_3a.hex_a7.Def_ThermalMPSChain_GrowthSets
set_option autoImplicit false

open scoped BigOperators Matrix Nat

open ThermalMPSChain
open Classical

namespace L72Aux

lemma edge_eq (m v : ℕ) : edgeSites (m + 1) v = Finset.Icc v (v + m) := by
  unfold edgeSites; congr 1

lemma edge2_eq (v : ℕ) : edgeSites 2 v = Finset.Icc v (v + 1) := by
  unfold edgeSites; congr 1

/-- The coarse block of a vertex. -/
lemma cb_mem (m x w : ℕ) (hm : 1 ≤ m) (hw : w ∈ Finset.Icc (x + 1) (x + 1 + m)) :
    (w - 1) / m + 1 ∈ Finset.Icc (x / m + 1) (x / m + 1 + 1) := by
  rw [Finset.mem_Icc] at hw ⊢
  have h1 : x / m ≤ (w - 1) / m := Nat.div_le_div_right (by omega)
  have h2 : (w - 1) / m ≤ (x + m) / m := Nat.div_le_div_right (by omega)
  rw [Nat.add_div_right x (by omega)] at h2
  omega

lemma bound (n m x : ℕ) (hm : 1 ≤ m) (hx : x < n + 1 - (m + 1)) :
    x / m < (n + m - 1) / m + 1 - 2 := by
  have hn : m + 1 ≤ n := by omega
  have h1 : (n + m - 1) / m = (n - 1) / m + 1 := by
    rw [show n + m - 1 = (n - 1) + m by omega, Nat.add_div_right _ (by omega)]
  have h2 : (n - 1) / m = (n - m - 1) / m + 1 := by
    rw [show n - 1 = (n - m - 1) + m by omega, Nat.add_div_right _ (by omega)]
  have h3 : x / m ≤ (n - m - 1) / m := Nat.div_le_div_right (by omega)
  omega

end L72Aux

open L72Aux in
/-- **Lemma 7.2 (Coarse graining in K).** arXiv:2602.13386v2, Lemma 7.2, p. 18.

For every `K ≥ 2`, every `j ∈ {0, 1, …, K - 2}` and all `t, ℓ`,
`P^{(K)}_{t,(K-1)ℓ-j} ≤ (K - 1)^{t-1} P^{(2)}_{t,ℓ}`, where `P^{(K)}` is counted on the `n`-vertex
line and `P^{(2)}` on the coarse-grained line of `⌈n/(K-1)⌉` vertices (the blocks
`B_s = {(s-1)(K-1)+1, …, s(K-1)}` of the proof).

**Formalization Note.** `⌈n/(K-1)⌉` is `(n + K - 2) / (K - 1)`. -/
theorem solution (n K : ℕ) (hK : 2 ≤ K) (j : ℕ) (hj : j ≤ K - 2) (t ℓ : ℕ) :
    growthCount K n t ((K - 1) * ℓ - j) ≤
      (K - 1) ^ (t - 1) * growthCount 2 ((n + K - 2) / (K - 1)) t ℓ := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [show m + 1 - 1 = m by omega, show n + (m + 1) - 2 = n + m - 1 by omega]
  have hj' : j ≤ m - 1 := by omega
  set N := (n + m - 1) / m with hN
  set L' := m * ℓ - j with hL'
  -- the coarse-graining map
  let Φ : (Fin t → Fin (n + 1 - (m + 1))) → (Fin t → Fin (N + 1 - 2)) :=
    fun e s => ⟨(e s).val / m, bound n m (e s).val hm (e s).isLt⟩
  have hΦval : ∀ e s, ((Φ e s : Fin (N + 1 - 2)) : ℕ) = (e s).val / m := fun _ _ => rfl
  -- valid sequences start at vertex 1
  have hstart : ∀ e ∈ growthSeqs (m + 1) n t L', ∀ s : Fin t, s.val = 0 → (e s).val = 0 := by
    intro e he s hs
    rw [growthSeqs, Finset.mem_filter] at he
    have h := he.2.1.2.1 s hs
    simp only [edge_eq, Finset.mem_Icc] at h
    omega
  -- membership in the union
  have hunion : ∀ e ∈ growthSeqs (m + 1) n t L', ∀ w : ℕ,
      (∃ s : Fin t, w ∈ Finset.Icc ((e s).val + 1) ((e s).val + 1 + m)) ↔ w ∈ Finset.Icc 1 L' := by
    intro e he w
    rw [growthSeqs, Finset.mem_filter] at he
    rw [← he.2.2, growthUnion, Finset.mem_biUnion]
    simp only [Finset.mem_univ, true_and, edge_eq]
  -- the map lands in the coarse growth sequences
  have hmaps : ∀ e ∈ growthSeqs (m + 1) n t L', Φ e ∈ growthSeqs 2 N t ℓ := by
    intro e he
    have he' := he
    rw [growthSeqs, Finset.mem_filter] at he'
    obtain ⟨_, ⟨htpos, hfirst, hgrow⟩, _⟩ := he'
    beta_reduce at hfirst hgrow
    rw [growthSeqs, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ⟨htpos, ?_, ?_⟩, ?_⟩
    · intro s hs
      beta_reduce
      rw [edge2_eq, Finset.mem_Icc, hΦval, hstart e he s hs]
      simp
    · intro s hs
      beta_reduce
      obtain ⟨w, hw⟩ := hgrow s hs
      rw [Finset.mem_inter, Finset.mem_biUnion] at hw
      obtain ⟨hws, r, hr, hwr⟩ := hw
      refine ⟨(w - 1) / m + 1, ?_⟩
      rw [Finset.mem_inter, Finset.mem_biUnion]
      rw [edge_eq] at hws hwr
      refine ⟨?_, r, hr, ?_⟩
      · rw [edge2_eq, hΦval]; exact cb_mem m _ w hm hws
      · rw [edge2_eq, hΦval]; exact cb_mem m _ w hm hwr
    · ext c
      rw [growthUnion, Finset.mem_biUnion]
      beta_reduce
      simp only [Finset.mem_univ, true_and, edge2_eq, hΦval]
      constructor
      · rintro ⟨s, hc⟩
        rw [Finset.mem_Icc] at hc ⊢
        -- the vertex w with block c
        have hw : ∃ w, w ∈ Finset.Icc ((e s).val + 1) ((e s).val + 1 + m) ∧ (w - 1) / m + 1 = c := by
          by_cases hc1 : c = (e s).val / m + 1
          · exact ⟨(e s).val + 1, by rw [Finset.mem_Icc]; omega, by rw [hc1]; simp⟩
          · refine ⟨(e s).val + 1 + m, by rw [Finset.mem_Icc]; omega, ?_⟩
            rw [show (e s).val + 1 + m - 1 = (e s).val + m by omega, Nat.add_div_right _ (by omega)]
            omega
        obtain ⟨w, hw1, hw2⟩ := hw
        have hwL := (hunion e he w).mp ⟨s, hw1⟩
        rw [Finset.mem_Icc] at hwL
        have hmℓ : w ≤ m * ℓ := by omega
        have hlt : (w - 1) / m < ℓ := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have h1 : w - 1 < m * ℓ := by omega
          calc w - 1 < m * ℓ := h1
            _ = ℓ * m := mul_comm _ _
        exact ⟨by rw [← hw2]; exact Nat.le_add_left 1 _, by rw [← hw2]; exact hlt⟩
      · intro hc
        rw [Finset.mem_Icc] at hc
        set w := m * (c - 1) + 1 with hw
        have hwL : w ∈ Finset.Icc 1 L' := by
          rw [Finset.mem_Icc]
          refine ⟨by omega, ?_⟩
          have h1 : m * (c - 1) ≤ m * (ℓ - 1) := Nat.mul_le_mul_left m (by omega)
          have h2 : m * (ℓ - 1) + m = m * ℓ := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        obtain ⟨s, hs⟩ := (hunion e he w).mpr hwL
        refine ⟨s, ?_⟩
        have := cb_mem m _ w hm hs
        have hcw : (w - 1) / m + 1 = c := by
          rw [hw, show m * (c - 1) + 1 - 1 = m * (c - 1) by omega,
            Nat.mul_div_cancel_left _ (by omega)]
          omega
        rw [hcw] at this
        exact this
  -- fibers are small
  have hfiber : ∀ f ∈ (growthSeqs (m + 1) n t L').image Φ,
      ((growthSeqs (m + 1) n t L').filter (fun e => Φ e = f)).card ≤ m ^ (t - 1) := by
    intro f _
    let g : (Fin t → Fin (n + 1 - (m + 1))) → (Fin (t - 1) → Fin m) :=
      fun e i => ⟨(e ⟨i.val + 1, by omega⟩).val % m, Nat.mod_lt _ (by omega)⟩
    have hinj : Set.InjOn g ((growthSeqs (m + 1) n t L').filter (fun e => Φ e = f) : Set _) := by
      intro e he e' he' hg
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at he he'
      funext s
      apply Fin.ext
      by_cases hs : s.val = 0
      · rw [hstart e he.1 s hs, hstart e' he'.1 s hs]
      · have hdiv : (e s).val / m = (e' s).val / m := by
          have h1 := congrFun he.2 s
          have h2 := congrFun he'.2 s
          rw [← h2] at h1
          have := congrArg Fin.val h1
          simpa [Φ] using this
        have hmod : (e s).val % m = (e' s).val % m := by
          have := congrFun hg ⟨s.val - 1, by omega⟩
          have := congrArg Fin.val this
          simp only [g] at this
          have hsi : (⟨s.val - 1 + 1, by omega⟩ : Fin t) = s := Fin.ext (by simp; omega)
          rw [hsi] at this
          exact this
        rw [← Nat.div_add_mod (e s).val m, ← Nat.div_add_mod (e' s).val m, hdiv, hmod]
    calc ((growthSeqs (m + 1) n t L').filter (fun e => Φ e = f)).card
        ≤ (Finset.univ : Finset (Fin (t - 1) → Fin m)).card :=
          Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
      _ = m ^ (t - 1) := by simp
  -- conclusion
  unfold growthCount
  calc (growthSeqs (m + 1) n t L').card
      ≤ m ^ (t - 1) * ((growthSeqs (m + 1) n t L').image Φ).card :=
        Finset.card_le_mul_card_image _ _ hfiber
    _ ≤ m ^ (t - 1) * (growthSeqs 2 N t ℓ).card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro f hf
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hf
        exact hmaps e he
