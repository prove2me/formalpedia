-- Prove2me | solution 1 for CommittedLiquidity.BreakEven.VA_decreasing
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:04.201216+00:00
-- url     : https://prove2.me/submissions/a49b3d04-adaa-433c-9209-8f182bf0dd04

import Mathlib
import Definitions.hex_24.hex_57.Def_CommittedLiquidity_BreakEven_Model

open CommittedLiquidity.BreakEven

private lemma model_bounds (p : Params) (hp : p.Standing) :
    0 < p.q ∧ p.q < 1 ∧ 0 < p.D1 ∧ p.D1 < p.Plow ∧ 0 < p.D2 ∧
    p.D2 < p.θbar ∧ ∀ s, 0 < p.prior s ∧ 0 < p.lower s ∧ p.lower s < p.D2 := by
  rcases hp with ⟨hw, hr, hq, hB, hBG, ha, ha1, hl, hF, hqlo, hbar⟩
  have hGD : p.θG < p.D2 := hl .G
  have hG := hB.trans hBG
  have hD := hG.trans hGD
  have hq0 : 0 < p.q := lt_trans (by positivity) hqlo
  have hlowq : p.Plow < p.q * p.D2 := by
    have hg : p.θG / (2 * p.D2) < p.q - 1 / 2 := by linarith only [hqlo]
    rw [div_lt_iff₀ (by positivity)] at hg
    unfold Params.Plow
    linarith only [hg, hBG]
  let x := (1 - p.E - p.F) * p.rD
  have hx : 0 < x := mul_pos hw (by linarith only [hr])
  have heq : p.D1 = p.q * x := by unfold Params.D1 x; ring
  have heq' : p.D2 = x + p.F := rfl
  have hD1 : 0 < p.D1 := heq.symm ▸ mul_pos hq0 hx
  have hx1 : p.D1 < x := heq.trans_lt (mul_lt_of_lt_one_left hx hq)
  have hlow : p.D1 < p.Plow := by
    unfold Params.Plow
    linarith only [hx1, hF, hB, heq']
  have hL := hD1.trans hlow
  have hden : 0 < 1 - p.D1 / p.Plow := sub_pos.mpr ((div_lt_one hL).mpr hlow)
  have hbarD : p.D2 < p.θbar := by
    refine lt_trans ((lt_div_iff₀ hden).mpr ?_) hbar
    have hm : x < p.D2 * p.D1 / p.Plow := by
      rw [lt_div_iff₀ hL, heq]
      linarith only [mul_lt_mul_of_pos_left hlowq hx]
    rw [mul_sub, mul_one, ← mul_div_assoc]
    linarith only [hm, heq']
  refine ⟨hq0, hq, hD1, hlow, hD, hbarD, fun s => ⟨?_, ?_, hl s⟩⟩
  · cases s
    · exact ha
    · exact sub_pos.mpr ha1
  · cases s
    · exact hG
    · exact hB

private noncomputable def gain (a t P : ℝ) := (t - a) * (t + a - 2 * P) / P

private lemma payoff_eq (p : Params) :
    p.VA = fun P => ∑ s : State,
      (p.prior s * p.D1 / (p.θbar - p.lower s)) * gain (p.lower s) (p.θstar P) P := by
  funext P
  unfold Params.VA
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  norm_num [Nat.choose, Params.πs, Params.probBelow, gain]
  ring

private lemma gain_lt {a u v P Q : ℝ} (ha : 0 < a) (hav : a < v)
    (hP : 0 < P) (hPQ : P < Q) (hPv : P < v) (hvu : v ≤ u) :
    gain a v Q < gain a u P := by
  refine lt_of_lt_of_le (b := gain a v P) ?_ ?_
  · unfold gain
    rw [div_lt_div_iff₀ (hP.trans hPQ) hP]
    linarith only [mul_pos (mul_pos (sub_pos.mpr hav) (add_pos (ha.trans hav) ha))
      (sub_pos.mpr hPQ)]
  · apply div_le_div_of_nonneg_right _ hP.le
    have hsum : 0 ≤ u + v - 2 * P := by linarith only [hPv, hvu]
    linarith only [mul_nonneg (sub_nonneg.mpr hvu) hsum]

theorem solution (p : Params) (hp : p.Standing) :
    ContinuousOn p.VA (Set.Icc p.Plow (p.q * p.D2)) ∧
      StrictAntiOn p.VA (Set.Ico p.Plow (p.q * p.D2)) := by
  obtain ⟨hq0, hq, hD1, hlow, hD2, hbar, hs⟩ := model_bounds p hp
  have hpos (P : ℝ) (h : p.Plow ≤ P) : 0 < P := (hD1.trans hlow).trans_le h
  have hden (P : ℝ) (h : p.Plow ≤ P) : 0 < 1 - p.q * p.D1 / P :=
    sub_pos.mpr ((div_lt_one (hpos P h)).mpr
      (((mul_lt_of_lt_one_left hD1 hq).trans hlow).trans_le h))
  rw [payoff_eq]
  constructor
  · have hne : ∀ P ∈ Set.Icc p.Plow (p.q * p.D2), P ≠ 0 :=
      fun P h => (hpos P h.1).ne'
    have ht : ContinuousOn p.θstar (Set.Icc p.Plow (p.q * p.D2)) := by
      unfold Params.θstar
      exact continuousOn_const.div
        (continuousOn_const.sub (continuousOn_const.div continuousOn_id hne))
        (fun P h => (hden P h.1).ne')
    refine continuousOn_finsetSum _ fun s _ => continuousOn_const.mul ?_
    unfold gain
    exact ((ht.sub continuousOn_const).mul ((ht.add continuousOn_const).sub
      (continuousOn_const.mul continuousOn_id))).div continuousOn_id hne
  · intro P hP Q hQ hPQ
    have hP0 := hpos P hP.1
    have hQ0 := hpos Q hQ.1
    have hQD : Q < p.D2 := hQ.2.trans (mul_lt_of_lt_one_left hD2 hq)
    have htQ : p.D2 ≤ p.θstar Q := by
      apply (le_div_iff₀ (hden Q hQ.1)).mpr
      rw [mul_sub, mul_one, ← mul_div_assoc]
      apply sub_le_sub_left
      apply (le_div_iff₀ hQ0).mpr
      linarith only [mul_lt_mul_of_pos_right hQ.2 hD1]
    have ht : p.θstar Q ≤ p.θstar P := by
      have hn : 0 ≤ p.D2 - p.D1 := sub_nonneg.mpr
        (hlow.le.trans (hQ.1.trans hQD.le))
      exact div_le_div_of_nonneg_left hn (hden P hP.1)
        (sub_le_sub_left (div_lt_div_of_pos_left (mul_pos hq0 hD1) hP0 hPQ).le _)
    refine Finset.sum_lt_sum_of_nonempty ⟨State.G, Finset.mem_univ _⟩ fun s _ => ?_
    obtain ⟨hprior, ha, haD⟩ := hs s
    exact mul_lt_mul_of_pos_left
      (gain_lt ha (haD.trans_le htQ) hP0 hPQ ((hPQ.trans hQD).trans_le htQ) ht)
      (div_pos (mul_pos hprior hD1) (sub_pos.mpr (haD.trans hbar)))
