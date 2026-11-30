-- Prove2me | solution 1 for Hadamard668.hammingInt_rotate_common
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:01:38.02755+00:00
-- url     : https://prove2.me/submissions/7615a2a2-274d-41f1-89d9-185a51b58cb7

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
import Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs ys : List ℤ}
    (hlen : xs.length = ys.length) (k : Nat) :
    hammingInt (xs.rotate k) (ys.rotate k) = hammingInt xs ys := by
  unfold hammingInt
  rw [← List.zipWith_rotate_distrib
    (fun x y : ℤ => if x == y then 0 else 1) xs ys k hlen]
  exact (List.rotate_perm _ _).sum_eq
end Hadamard668
