-- Prove2me | solution 1 for SpatialStringTensionCerts.one_le_pow_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:06:46.542401+00:00
-- url     : https://prove2.me/submissions/9985ee95-aad6-46ec-9b43-8125b04f89dc

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution (M r : Nat) (hM : 1 ≤ M) : 1 ≤ M ^ r := by
  exact Nat.one_le_pow _ _ hM
