-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.hypercube_L2_strict_submaximal_pair_exists
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:33:00.797258+00:00
-- url     : https://prove2.me/submissions/9a4f8a20-0f65-4d22-9659-ed83b2c70843

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
import Theorems.hex_f5.hex_fa.Thm_HypercubeBirkhoffGapV3_hypercube_cross_ratio_weight_invariance_and_rigidity
import Theorems.hex_d5.hex_31.Thm_HypercubeBirkhoffGapV3_spinBit_inj_mod

open HypercubeBirkhoffGapV3

theorem solution
    (L : Nat) (hL : 2 ≤ L) (σ σ' : Nat → Int)
    (hσ  : ∀ m, m < L → σ m = 1 ∨ σ m = -1)
    (hσ' : ∀ m, m < L → σ' m = 1 ∨ σ' m = -1)
    (inPos : Nat → Bool)
    (jw kw : Nat) (hjw : jw < 2 ^ L) (hkw : kw < 2 ^ L)
    (hpos_w : inPos jw = true) (hneg_w : inPos kw = false) :
    (∃ j0 k0, j0 < 2 ^ L ∧ k0 < 2 ^ L ∧ inPos j0 = true ∧ inPos k0 = false ∧
      hypercubeCrossExp σ σ' (spinBit j0) (spinBit k0) L < 4 * (L : Int)) ∧
    (∃ j1 k1, j1 < 2 ^ L ∧ k1 < 2 ^ L ∧ inPos j1 = true ∧ inPos k1 = false ∧
      -4 * (L : Int) < hypercubeCrossExp σ σ' (spinBit j1) (spinBit k1) L) := by
  have hupper_ex : ∀ (u u' : Nat → Int),
      (∀ m, m < L → u m = 1 ∨ u m = -1) →
      (∀ m, m < L → u' m = 1 ∨ u' m = -1) →
      ∃ j0 k0, j0 < 2 ^ L ∧ k0 < 2 ^ L ∧ inPos j0 = true ∧ inPos k0 = false ∧
        hypercubeCrossExp u u' (spinBit j0) (spinBit k0) L < 4 * (L : Int) := by
    intro u u' hu hu'
    have hspin : ∀ x m, spinBit x m = 1 ∨ spinBit x m = -1 := by
      intro x m; unfold spinBit; by_cases h : (x / 2 ^ m) % 2 = 0 <;> simp [h]
    have h4le : 4 ≤ 2 ^ L := by
      have hmono : 2 ^ 2 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
      simpa using hmono
    have hthird : ∃ v, v < 2 ^ L ∧ v ≠ jw ∧ v ≠ kw := by
      by_cases h0 : 0 ≠ jw ∧ 0 ≠ kw
      · exact ⟨0, by omega, h0.1, h0.2⟩
      · by_cases h1 : 1 ≠ jw ∧ 1 ≠ kw
        · exact ⟨1, by omega, h1.1, h1.2⟩
        · exact ⟨2, by omega, by omega, by omega⟩
    rcases hthird with ⟨v, hv, hvj, hvk⟩
    have hle_all : ∀ j k, hypercubeCrossExp u u' (spinBit j) (spinBit k) L ≤ 4 * (L : Int) := fun j k =>
      (hypercube_cross_ratio_weight_invariance_and_rigidity L u u' (spinBit j) (spinBit k)
        hu hu' (fun m _ => hspin j m) (fun m _ => hspin k m)).2.1.2
    have hrig : ∀ j k, hypercubeCrossExp u u' (spinBit j) (spinBit k) L = 4 * (L : Int) →
        ∀ m, m < L → spinBit j m = u m ∧ spinBit k m = -u m := by
      intro j k heq m hm
      have h := (hypercube_cross_ratio_weight_invariance_and_rigidity L u u' (spinBit j) (spinBit k)
        hu hu' (fun m _ => hspin j m) (fun m _ => hspin k m)).2.2.2 heq m hm
      exact ⟨h.2.1, h.2.2⟩
    cases hv_pos : inPos v
    · by_cases h1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L < 4 * (L : Int)
      · exact ⟨jw, kw, hjw, hkw, hpos_w, hneg_w, h1⟩
      · have heq1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L = 4 * (L : Int) := by
          have := hle_all jw kw; omega
        by_cases h2 : hypercubeCrossExp u u' (spinBit jw) (spinBit v) L < 4 * (L : Int)
        · exact ⟨jw, v, hjw, hv, hpos_w, hv_pos, h2⟩
        · have heq2 : hypercubeCrossExp u u' (spinBit jw) (spinBit v) L = 4 * (L : Int) := by
            have := hle_all jw v; omega
          have hbits : ∀ m, m < L → spinBit kw m = spinBit v m := fun m hm => by
            rw [(hrig jw kw heq1 m hm).2, (hrig jw v heq2 m hm).2]
          have heq_kv := spinBit_inj_mod L kw v hkw hv hbits
          exact absurd heq_kv.symm hvk
    · by_cases h1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L < 4 * (L : Int)
      · exact ⟨jw, kw, hjw, hkw, hpos_w, hneg_w, h1⟩
      · have heq1 : hypercubeCrossExp u u' (spinBit jw) (spinBit kw) L = 4 * (L : Int) := by
          have := hle_all jw kw; omega
        by_cases h2 : hypercubeCrossExp u u' (spinBit v) (spinBit kw) L < 4 * (L : Int)
        · exact ⟨v, kw, hv, hkw, hv_pos, hneg_w, h2⟩
        · have heq2 : hypercubeCrossExp u u' (spinBit v) (spinBit kw) L = 4 * (L : Int) := by
            have := hle_all v kw; omega
          have hbits : ∀ m, m < L → spinBit jw m = spinBit v m := fun m hm => by
            rw [(hrig jw kw heq1 m hm).1, (hrig v kw heq2 m hm).1]
          have heq_jv := spinBit_inj_mod L jw v hjw hv hbits
          exact absurd heq_jv.symm hvj
  refine ⟨hupper_ex σ σ' hσ hσ', ?_⟩
  rcases hupper_ex σ' σ hσ' hσ with ⟨j1, k1, hj1, hk1, hp1, hn1, hlt1⟩
  have hneg_swap : ∀ m, hypercubeCrossExp σ' σ (spinBit j1) (spinBit k1) m =
      -hypercubeCrossExp σ σ' (spinBit j1) (spinBit k1) m := by
    intro m
    induction m with
    | zero => simp [hypercubeCrossExp, sumFin]
    | succ m ih =>
      unfold hypercubeCrossExp at *
      simp only [sumFin, ih]; grind
  rw [hneg_swap L] at hlt1
  exact ⟨j1, k1, hj1, hk1, hp1, hn1, by omega⟩
