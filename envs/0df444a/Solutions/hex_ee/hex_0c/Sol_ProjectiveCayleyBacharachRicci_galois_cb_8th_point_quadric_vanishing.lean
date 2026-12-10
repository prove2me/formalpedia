-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.galois_cb_8th_point_quadric_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:03:04.527054+00:00
-- url     : https://prove2.me/submissions/be387500-66ce-46d1-8087-6374f0e93452

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution :
    (vcbF1 0 0 0 1 = 0 ∧ vcbF2 0 0 0 1 = 0 ∧ vcbF3 0 0 0 1 = 0) ∧
    (vcbF1 1 0 0 1 = 0 ∧ vcbF2 1 0 0 1 = 0 ∧ vcbF3 1 0 0 1 = 0) ∧
    (vcbF1 0 1 0 1 = 0 ∧ vcbF2 0 1 0 1 = 0 ∧ vcbF3 0 1 0 1 = 0) ∧
    (vcbF1 0 0 1 1 = 0 ∧ vcbF2 0 0 1 1 = 0 ∧ vcbF3 0 0 1 1 = 0) ∧
    (vcbF1 1 1 1 1 = 0 ∧ vcbF2 1 1 1 1 = 0 ∧ vcbF3 1 1 1 1 = 0) ∧
    (vcbF1 2 1 (-1) 1 = 0 ∧ vcbF2 2 1 (-1) 1 = 0 ∧ vcbF3 2 1 (-1) 1 = 0) ∧
    (vcbF1 (-1) 2 3 1 = 0 ∧ vcbF2 (-1) 2 3 1 = 0 ∧ vcbF3 (-1) 2 3 1 = 0) ∧
    (vcbF1 3213 119 756 3629 = 0 ∧ vcbF2 3213 119 756 3629 = 0 ∧ vcbF3 3213 119 756 3629 = 0) ∧
    (0 < (3629 : Nat) ∧ Nat.gcd 3213 3629 = 1 ∧ Nat.gcd 119 3629 = 1 ∧ Nat.gcd 756 3629 = 1) := by
  decide
