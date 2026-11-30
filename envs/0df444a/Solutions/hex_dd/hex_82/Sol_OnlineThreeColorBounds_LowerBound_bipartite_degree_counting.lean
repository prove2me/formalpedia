-- Prove2me | solution 1 for OnlineThreeColorBounds.LowerBound.bipartite_degree_counting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:58:43.787907+00:00
-- url     : https://prove2.me/submissions/98d5cf66-487d-4098-90b2-92ac91393be2

import Definitions.hex_fb.hex_86.Def_OnlineThreeColorBounds_LowerBound_History
set_option autoImplicit false

namespace OnlineThreeColorBounds.LowerBound
namespace OTCX

theorem m22_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s r : Finset V)
    (hparts : CoveringBipartition G s r) (d : ℕ)
    (hdeg : ∀ v ∈ s, d ≤ G.degree v) (i : ℕ) :
    s.card * d ≤ (r.filter (fun v => i ≤ G.degree v)).card * s.card +
      (r.card - (r.filter (fun v => i ≤ G.degree v)).card) * (i - 1) := by
  have hb := hparts.1
  have hsum := SimpleGraph.isBipartiteWith_sum_degrees_eq hb
  have h1 : s.card * d ≤ ∑ v ∈ s, G.degree v := by
    have := Finset.sum_le_sum hdeg
    simpa [Nat.mul_comm] using this
  have h2 : ∑ w ∈ r, G.degree w ≤
      ∑ w ∈ r, (if i ≤ G.degree w then s.card else i - 1) := by
    refine Finset.sum_le_sum (fun w hw => ?_)
    split_ifs with hi
    · exact SimpleGraph.isBipartiteWith_degree_le' hb (by simpa using hw)
    · omega
  have h3 : ∑ w ∈ r, (if i ≤ G.degree w then s.card else i - 1) =
      (r.filter (fun v => i ≤ G.degree v)).card * s.card +
      (r.card - (r.filter (fun v => i ≤ G.degree v)).card) * (i - 1) := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, smul_eq_mul]
    congr 2
    have := Finset.card_filter_add_card_filter_not (s := r) (fun v => i ≤ G.degree v)
    omega
  have : ∑ v ∈ s, G.degree v = ∑ w ∈ r, G.degree w := hsum
  omega

theorem m22_bipartite_degree_counting {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s r : Finset V)
    (hparts : CoveringBipartition G s r) (d : ℕ) (hs : 1 ≤ s.card)
    (hd : 1 ≤ d) (hdeg : ∀ v ∈ s, d ≤ G.degree v) :
    (∀ i : ℕ, 1 ≤ i → i ≤ s.card →
      Int.ceil (((s.card : ℝ) * (d : ℝ) - (r.card : ℝ) * ((i : ℝ) - 1)) /
        ((s.card : ℝ) - (i : ℝ) + 1)) ≤
        ((r.filter (fun v => i ≤ G.degree v)).card : ℤ)) ∧
    (r.card < s.card → d ≤ (r.filter (fun v => 2 ≤ G.degree v)).card) := by
  refine ⟨fun i hi1 hia => ?_, fun hrs => ?_⟩
  · have hc := m22_core G s r hparts d hdeg i
    set bi := (r.filter (fun v => i ≤ G.degree v)).card with hbi
    have hbir : bi ≤ r.card := Finset.card_filter_le _ _
    rw [Int.ceil_le]
    have hpos : (0 : ℝ) < (s.card : ℝ) - (i : ℝ) + 1 := by
      have : (i : ℝ) ≤ s.card := by exact_mod_cast hia
      linarith
    rw [div_le_iff₀ hpos]
    have hcR : ((s.card * d : ℕ) : ℝ) ≤ ((bi * s.card + (r.card - bi) * (i - 1) : ℕ) : ℝ) := by
      exact_mod_cast hc
    push_cast [Nat.cast_sub hbir, Nat.cast_sub hi1] at hcR
    push_cast
    nlinarith
  · have hc := m22_core G s r hparts d hdeg 2
    set b2 := (r.filter (fun v => 2 ≤ G.degree v)).card with hb2
    have hbir : b2 ≤ r.card := Finset.card_filter_le _ _
    by_contra hlt
    push Not at hlt

    have e1 : b2 * s.card ≤ (d - 1) * s.card := Nat.mul_le_mul_right _ (by omega)
    have e2 : (d - 1) * s.card + s.card = s.card * d := by
      rw [Nat.mul_comm s.card d]; conv_rhs => rw [show d = (d - 1) + 1 by omega]
      ring
    have e3 : b2 * s.card = b2 * (s.card - 1) + b2 := by
      conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
      ring
    have e4 : b2 * (s.card - 1) ≤ (d - 1) * (s.card - 1) := Nat.mul_le_mul_right _ (by omega)
    have e5 : (d - 1) * s.card = (d - 1) * (s.card - 1) + (d - 1) := by
      conv_lhs => rw [show s.card = (s.card - 1) + 1 by omega]
      ring
    rw [show (2:ℕ) - 1 = 1 from rfl, Nat.mul_one] at hc
    omega

end OTCX
end OnlineThreeColorBounds.LowerBound

open OnlineThreeColorBounds.LowerBound in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s r : Finset V)
    (hparts : CoveringBipartition G s r) (d : ℕ) (hs : 1 ≤ s.card)
    (hd : 1 ≤ d) (hdeg : ∀ v ∈ s, d ≤ G.degree v) :
    (∀ i : ℕ, 1 ≤ i → i ≤ s.card →
      Int.ceil (((s.card : ℝ) * (d : ℝ) - (r.card : ℝ) * ((i : ℝ) - 1)) /
        ((s.card : ℝ) - (i : ℝ) + 1)) ≤
        ((r.filter (fun v => i ≤ G.degree v)).card : ℤ)) ∧
    (r.card < s.card → d ≤ (r.filter (fun v => 2 ≤ G.degree v)).card) :=
  OnlineThreeColorBounds.LowerBound.OTCX.m22_bipartite_degree_counting G s r hparts d hs hd hdeg
