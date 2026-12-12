-- Prove2me | solution 1 for QuantumMarginalMonogamy.tripartite_I3_purification_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T14:06:54.258999+00:00
-- url     : https://prove2.me/submissions/f464f404-a62b-4b86-af14-88ba253a2df0

import Mathlib
import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy
theorem solution
    (s pA pB pC pD pAB pAC pBC : Int) :
    let S4 := 2 * s - 2 * (pA + pB + pC + pD) + 2 * (pAB + pAC + pBC)
    let I3_ABC := s - pA - pB - pC + pAB + pAC + pBC - pD
    let I3_ABD := s - pA - pB - pD + pAB + pBC + pAC - pC
    let I3_ACD := s - pA - pC - pD + pAC + pBC + pAB - pB
    let I3_BCD := s - pB - pC - pD + pBC + pAC + pAB - pA
    S4 = 2 * I3_ABC ∧ I3_ABC = I3_ABD ∧ I3_ABD = I3_ACD ∧ I3_ACD = I3_BCD ∧
    (s = 6 → pA = 3 → pB = 3 → pC = 3 → pD = 3 → pAB = 2 → pAC = 2 → pBC = 2 → I3_ABC = 0) ∧
    (s = 2 → pA = 1 → pB = 1 → pC = 1 → pD = 1 → pAB = 1 → pAC = 1 → pBC = 1 → 2 * I3_ABC = s) := by
  intro S4 I3_ABC I3_ABD I3_ACD I3_BCD
  simp only [S4, I3_ABC, I3_ABD, I3_ACD, I3_BCD]
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_⟩
  · intro h1 h2 h3 h4 h5 h6 h7 h8; subst h1 h2 h3 h4 h5 h6 h7 h8; norm_num
  · intro h1 h2 h3 h4 h5 h6 h7 h8; subst h1 h2 h3 h4 h5 h6 h7 h8; norm_num
