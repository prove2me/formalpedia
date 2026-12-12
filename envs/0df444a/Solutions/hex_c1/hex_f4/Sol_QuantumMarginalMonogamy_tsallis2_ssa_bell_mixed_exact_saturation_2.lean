-- Prove2me | solution 2 for QuantumMarginalMonogamy.tsallis2_ssa_bell_mixed_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:11:15.068283+00:00
-- url     : https://prove2.me/submissions/eee3eaf0-1f0a-46a8-aa78-66d98d264c1b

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
  intro s pA pB pC pAB pAC pBC pABC I_AC I3 Delta_SSA
  have h1 : I_AC = (r - 1) * (dC - 1) := by grind
  have h2 : I3 = 2 * I_AC := by grind
  have h3 : Delta_SSA = -I_AC := by grind
  have h4 : 2 * Delta_SSA = -I3 := by grind
  have hpos : 0 < (r - 1) * (dC - 1) := Int.mul_pos (by omega) (by omega)
  exact ⟨h1, h2, h3, h4, by omega⟩
