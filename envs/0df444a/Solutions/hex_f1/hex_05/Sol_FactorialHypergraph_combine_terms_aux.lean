-- Prove2me | solution 1 for FactorialHypergraph.combine_terms_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:54:32.501123+00:00
-- url     : https://prove2.me/submissions/140790ee-6068-48d5-bf68-732f457763e4

import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_0f.hex_8b.Def_FactorialHypergraph_A3Apply

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {A B X Y C : ℝ} (hA : A ≤ 160 * C * X) (hB : B ≤ 4 * Y)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hC : 0 < C) : A + B ≤ (160 * C + 4) * (X + Y) := by
  nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 160) hC.le) hY0,
    mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hX0]
end FactorialHypergraph
