-- Prove2me | solution 1 for FactorialHypergraph.gMaj_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:48.982776+00:00
-- url     : https://prove2.me/submissions/15e7c4dd-0722-4064-ae1b-19095381d0ae

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : gMaj (p ^ e) = gLoc p := by
  unfold gMaj
  rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
end FactorialHypergraph
