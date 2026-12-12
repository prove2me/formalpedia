-- Prove2me | solution 1 for QuantumMarginalMonogamy.tsallis2_ssa_bell_mixed_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:07:36.638099+00:00
-- url     : https://prove2.me/submissions/011b3d7f-dc5c-44db-90fc-8db973b5555b

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (r dC : Int) (hr : 2 ≤ r) (hdC : 2 ≤ dC) :
    let s := r * dC
    let pA := dC
    let pB := dC
    let pC := r
    let pAB := r * dC
    let pAC := 1
    let pBC := 1
    let pABC := r
    let I_AC := s - pA - pC + pAC
    let I3 := s - pA - pB - pC + pAB + pAC + pBC - pABC
    let Delta_SSA := pB + pABC - pAB - pBC
    I_AC = (r - 1) * (dC - 1) ∧
    I3 = 2 * I_AC ∧
    Delta_SSA = -I_AC ∧
    2 * Delta_SSA = -I3 ∧
    Delta_SSA < 0 := by
  intro s pA pB pC pAB pAC pBC pABC I_AC I3 D
  simp only [s, pA, pB, pC, pAB, pAC, pBC, pABC, I_AC, I3, D]
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  nlinarith
