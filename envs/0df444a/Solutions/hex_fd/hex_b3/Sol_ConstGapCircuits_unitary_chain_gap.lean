-- Prove2me | solution 1 for ConstGapCircuits.unitary_chain_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:47:31.744668+00:00
-- url     : https://prove2.me/submissions/4bfded6f-a110-4239-b8bc-e776fb33ad68

import Theorems.hex_97.hex_19.Thm_ConstGapCircuits_CG_unitary_chain_part
import Theorems.hex_78.hex_93.Thm_ConstGapCircuits_CG_unitary_allpairs_le_chain
open scoped ComplexOrder
open ConstGapCircuits
theorem solution (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (SU n)) :
    opNorm (chainProjector n localUnitary ρ - invariantProjector ρ) ≤
      1 - 1 / (9 * (2 : ℝ)^45 * ((n - 1 : ℕ) : ℝ)) ∧
    opNorm (allPairsProjector n localUnitary ρ - invariantProjector ρ) ≤
      1 - 1 / (9 * (2 : ℝ)^45 * ((n - 1 : ℕ) : ℝ)) := by
  have h1 := CG.unitary_chain_part n hn ρ
  exact ⟨h1, le_trans (CG.unitary_allpairs_le_chain n hn ρ) h1⟩
