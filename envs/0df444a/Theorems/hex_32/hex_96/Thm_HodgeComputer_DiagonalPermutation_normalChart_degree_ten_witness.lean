-- Prove2me | Theorems.hex_32.hex_96.Thm_HodgeComputer_DiagonalPermutation_normalChart_degree_ten_witness
-- name    : HodgeComputer.DiagonalPermutation.normalChart_degree_ten_witness
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T15:50:10.681747+00:00
-- url     : https://prove2.me/theorems/3296ea81-c6f7-5a55-87b8-21361a8f5cd4
-- title:
--   DiagonalPermutation: normal-chart certificate at denominator degree ten
-- statement:
--   For the diagonal-permutation instance $(F, A)$ with $q = 1$, there exist a homogeneous denominator $S$ of degree exactly $10$, numerator components $W_j$ homogeneous of degree $11$, and a quotient $Q$, such that $S \neq 0$, $\operatorname{IsRelPrime}(F, S)$, and
--
--   $$\operatorname{defect}\bigl(F, A, PS, 1, N\bigr) = F^{2} Q$$
--
--   with the normal-chart numerator $N$ built from $(S, W)$, where $P = \partial_0 F$. This is the certificate problem for the DiagonalPermutation normal chart specialized to a single even denominator degree — the same degree-ten cut used for the rank-one-biquartic and polarized-K3 parallels. It is the middle node of the chain `certificate_defect` → `normalChart_degree_ten_witness` → `normalChart_degree_ten_e2` replicated from those sibling missions: a degree-ten witness discharges `certificate_defect` because a nonzero homogeneous polynomial of degree ten has total degree ten.
-- source:
--   Child node of HodgeComputer.DiagonalPermutation.certificate_defect (Prove2Me mission: Simultaneous permutations, standard sector); degree-ten cut replicated from HodgeComputer.RankOneBiquartic.normalChart_degree_ten_witness and HodgeComputer.PolarizedK3Remainder.normalChart_degree_ten_witness.

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation

theorem HodgeComputer.DiagonalPermutation.normalChart_degree_ten_witness :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous 10 ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous 11) ∧
      defect F A (NormalChart.denominator F S) 1 (NormalChart.numerator F A S W) = F ^ 2 * Q := by sorry
