-- Prove2me | solution 1 for KPathInertiaSylvesterCore.thm1_graham_pollak_threshold_determinants_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:23:30.424949+00:00
-- url     : https://prove2.me/submissions/ab8f3244-98ea-4f2d-b65b-612d70e9eb62

theorem solution (k : Nat) (_hk : 3 ≤ k) :
    -- (a) T_{k+1}^{(k)} determinant = antisym(2) * sym2x2(2*k - 2*(k-1)) = 4
    ((2 : Int) * ((2 : Int) * (k : Int) - 2 * ((k : Int) - 1)) = 4) ∧
    -- (b) T_{k+2}^{(k)} 3x3 symmetric Gram determinant = 7 - k
    (let ki : Int := (k : Int)
     let detT : Int :=
       2 * (3 * (ki - 1) - 2 * (ki - 2)) - 1 * ((ki - 1) - 2 * (ki - 2)) + (ki - 2) * (2 - 6)
     detT = 7 - ki ∧ (detT = 0 ↔ k = 7) ∧ (8 ≤ k → detT < 0)) ∧
    -- (c) B_{k+2}^{(k)} 4x4 bordered symmetric determinant (reduced to 3x3 cofactor) = k - 8
    (let ki : Int := (k : Int)
     let detB : Int :=
       (ki - 3) * (-2 + 6) - (ki - 3) * (-4 + 2) - (ki - 2) * (6 - 1)
     detB = ki - 8 ∧ (detB = 0 ↔ k = 8) ∧ (9 ≤ k → 0 < detB)) := by
  refine ⟨by omega, ?_, ?_⟩
  · dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · constructor <;> intro h <;> omega
    · intro h8; omega
  · dsimp only
    refine ⟨by omega, ?_, ?_⟩
    · constructor <;> intro h <;> omega
    · intro h9; omega
