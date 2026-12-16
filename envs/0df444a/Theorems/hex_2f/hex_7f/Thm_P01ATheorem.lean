-- Prove2me | Theorems.hex_2f.hex_7f.Thm_P01ATheorem
-- name    : P01ATheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:53:52.21961+00:00
-- url     : https://prove2.me/theorems/2f7fbd53-c7bd-52a1-b310-940e04a77f3c
-- title:
--   Mixed-size symmetric blocks admit a sparse fan-in-three circuit
-- statement:
--   For a Boolean function on m bits, suppose the accepted set contains at most 2^D inputs (D positive) and is symmetric separately in b large blocks of sizes at least M>D and small nonempty blocks of sizes u_j<M. There are r further unrestricted bits. Put W=∏(u_j+1), B=2^b binom(L+b,b) W. For any nonnegative L with (M/D)^(L+1)>2^D, including floor(D/log₂(M/D)), the number V of accepted signatures is at most min(2^D,2^r B). There is a fan-in-three Boolean circuit with at most 6m+5B+2·2^r+2V gates. Constants and fanout are free.
-- source:
--   P01, 20261206T132600Z.

import Definitions.hex_ed.hex_68.Def_P01AResult

theorem P01ATheorem {b s r D M L : ℕ} (d : MixedBlocks.Sizes b) (u : MixedBlocks.Sizes s)
    (F : Finset (MixedBlocks.Data d u r))
    (hD : 0 < D) (hm : D < M) (hl : 2^D * D^(L+1) < M^(L+1))
    (hd : ∀ i, M ≤ d i) (hu : ∀ j, 0 < u j) (hsmall : ∀ j, u j < M)
    (hf : F.card ≤ 2^D)
    (symm : ∀ x y : MixedBlocks.Data d u r,
      MixedBlocks.signature x = MixedBlocks.signature y → (x ∈ F ↔ y ∈ F)) :
    MixedBlocks.Bound d u r D M L F := by sorry
