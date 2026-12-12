-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.sum1_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:04:38.241513+00:00
-- url     : https://prove2.me/submissions/ffa9df31-2404-405a-871f-a2ad5ff8a931

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) → sum1 f n ≤ sum1 g n
  | 0, _ => by simp [sum1]
  | n + 1, h => by
    simp only [sum1]
    have h1 := solution n (fun k hk1 hkn => h k hk1 (by omega))
    have h2 := h (n + 1) (by omega) (by omega)
    omega
