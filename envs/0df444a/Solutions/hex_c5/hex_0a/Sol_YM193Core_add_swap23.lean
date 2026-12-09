-- Prove2me | solution 1 for YM193Core.add_swap23
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:51:33.505512+00:00
-- url     : https://prove2.me/submissions/bce1a425-38ac-456d-8da4-12820e732fc9

import Theorems.hex_1e.hex_9a.Thm_YM193Core_add_assoc_c
import Theorems.hex_7a.hex_68.Thm_YM193Core_add_comm_c

open YM193Core

theorem solution (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d)
    _ = ((a + b) + c) + d := (add_assoc_c (a + b) c d).symm
    _ = (a + (b + c)) + d := congrArg (· + d) (add_assoc_c a b c)
    _ = (a + (c + b)) + d := congrArg (fun x => (a + x) + d) (add_comm_c b c)
    _ = ((a + c) + b) + d := congrArg (· + d) (add_assoc_c a c b).symm
    _ = (a + c) + (b + d) := add_assoc_c (a + c) b d
