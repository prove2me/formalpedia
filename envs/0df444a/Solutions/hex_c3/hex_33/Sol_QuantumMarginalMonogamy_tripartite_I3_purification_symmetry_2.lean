-- Prove2me | solution 2 for QuantumMarginalMonogamy.tripartite_I3_purification_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:10:02.202854+00:00
-- url     : https://prove2.me/submissions/6a6b4a06-6602-40d1-8608-dc9990603d94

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
  omega
