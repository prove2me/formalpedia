-- Prove2me | Theorems.hex_2a.hex_a0.Thm_Ragel2026DetRank_perTensor_eq_sum
-- name    : Ragel2026DetRank.perTensor_eq_sum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:04:07.009867+00:00
-- url     : https://prove2.me/theorems/2aa053d6-2235-5cb7-9dcc-f66db39324f6
-- title:
--   The Houston-Goucher-Johnston formula as a tensor identity
-- statement:
--   In characteristic 2, per_n is the sum over subsets S with |S| ≠ 1 of the rank-1 tensors whose r-th factor is the sum of e*_c over c in S △ {r}.
-- source:
--   I. Ragel, The Tensor Rank of the n x n Determinant over F_2 is 2^n - n, arXiv:2612.14642 (2026), Section 1, formula displayed after Eq. (1)

import Definitions.hex_84.hex_a9.Def_Ragel2026DetRank_Defs
import Mathlib

namespace Ragel2026DetRank

open Finset Module
open scoped TensorProduct

theorem perTensor_eq_sum {F : Type} [Field F] {n : ℕ} [CharP F 2] :
    perTensor F n = ∑ S ∈ univ.filter (fun S : Finset (Fin n) => S.card ≠ 1),
      ⨂ₜ[F] r : Fin n, ∑ c ∈ symmDiff S {r}, coordForm F c := by
  sorry

end Ragel2026DetRank
