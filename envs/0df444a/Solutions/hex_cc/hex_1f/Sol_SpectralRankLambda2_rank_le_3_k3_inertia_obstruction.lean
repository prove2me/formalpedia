-- Prove2me | solution 1 for SpectralRankLambda2.rank_le_3_k3_inertia_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:12:34.359636+00:00
-- url     : https://prove2.me/submissions/7d0d3d19-6858-457b-8b89-f07e28e4acf9

import Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35

open SpectralRankLambda2

theorem solution
    (l1 l2 l3 prod : Int)
    (hOrd : l2 ≤ l1)
    (hTr : l1 + l2 + l3 = 0)
    (hDet : l1 * l2 * l3 = prod)
    (hPos : 0 < prod) :
    l2 < 0 := by
  cases hSign : decide (0 ≤ l2) with
  | false =>
    have hlt : ¬ (0 ≤ l2) := by
      intro h
      have : decide (0 ≤ l2) = true := decide_eq_true h
      rw [this] at hSign
      cases hSign
    omega
  | true =>
    have hge : 0 ≤ l2 := of_decide_eq_true hSign
    have h1 : 0 ≤ l1 := by omega
    have h3 : l3 ≤ 0 := by omega
    have h12 : 0 ≤ l1 * l2 := Int.mul_nonneg h1 hge
    have h123 : l1 * l2 * l3 ≤ 0 := by
      have hn : 0 ≤ -l3 := by omega
      have hp : 0 ≤ l1 * l2 * (-l3) := Int.mul_nonneg h12 hn
      rw [Int.mul_neg] at hp
      omega
    omega
