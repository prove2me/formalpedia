-- Prove2me | Theorems.hex_22.hex_d2.Thm_HodgeComputer_DiagonalPermutation_normalChart_degree_ten_e2
-- name    : HodgeComputer.DiagonalPermutation.normalChart_degree_ten_e2
-- status  : Open
-- author  : @pageman
-- created : 2026-12-05T15:50:15.276129+00:00
-- url     : https://prove2.me/theorems/22d227fd-62c4-5184-a561-dd74c2af792e
-- title:
--   DiagonalPermutation: residue equation at denominator degree ten
-- statement:
--   For the diagonal-permutation instance $(F, A)$ with $q = 1$, there exist a homogeneous denominator $S$ of degree exactly $10$, numerator components $W_j$ of degree $11$, and a quotient $Q$, such that $S \neq 0$, $\operatorname{IsRelPrime}(F, S)$, and
--
--   $$\operatorname{residue}_{F,A}(S, W) = F \cdot Q.$$
--
--   This is the second normalized equation $E_2$ of the normal chart at the fixed even degree cut. Together with the automatic first normalized equation $E_1$ (the proved identity `NormalChart.directional_eq_source`) it yields a degree-ten cleared certificate: the reduction to `normalChart_degree_ten_witness` uses only that identity and `NormalChart.residue_eq_divergenceNumerator`. Existence is open; this node is the frontier of the degree-ten cut for `HodgeComputer.DiagonalPermutation.certificate_defect`.
-- source:
--   Child node of HodgeComputer.DiagonalPermutation.normalChart_degree_ten_witness; replicated from HodgeComputer.RankOneBiquartic.normalChart_degree_ten_e2 and HodgeComputer.PolarizedK3Remainder.normalChart_degree_ten_e2.

import Definitions.hex_8b.hex_62.Def_HodgeComputerDiagonalPermutation
import Definitions.hex_90.hex_da.Def_HodgeComputerNormalChart

set_option autoImplicit false
open HodgeComputer HodgeComputer.DiagonalPermutation

theorem HodgeComputer.DiagonalPermutation.normalChart_degree_ten_e2 :
    ∃ (S : AmbientPoly n) (W : Fin 5 → AmbientPoly n) (Q : AmbientPoly n),
      S ≠ 0 ∧ S.IsHomogeneous 10 ∧ IsRelPrime F S ∧
      (∀ j, (W j).IsHomogeneous 11) ∧
      NormalChart.residue F A S W = F * Q := by sorry
