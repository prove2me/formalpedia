-- Prove2me | solution 2 for ThreeSum.WantedPairs.pairs_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:41.591369+00:00
-- url     : https://prove2.me/submissions/aa7fd2f9-6bfd-44e3-99ae-5cd11dd7d60b

import Mathlib
import Definitions.hex_e2.hex_d9.Def_Submission_ThreeSum_SourceBucketView
import Definitions.hex_99.hex_d2.Def_Submission_ThreeSum_RawAKeyLists
import Definitions.hex_69.hex_a7.Def_Submission_ThreeSum_LightResidues
import Definitions.hex_37.hex_9d.Def_Submission_ThreeSum_WantedPairs
set_option autoImplicit false
open ThreeSum ThreeSum.WantedPairs
open Light SourceBuckets
open scoped BigOperators
set_option maxHeartbeats 1200000
theorem solution (μ : ℕ → ℤ) (offsets flat : ℕ) (left : ℕ → ℕ) :
    pairs μ offsets flat left 0=[] := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pairs; try unfold offsets; try unfold flat; first | rfl | simp_all | ring | omega | grind | aesop)
