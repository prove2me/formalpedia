-- Prove2me | solution 1 for CounterexampleCertificate.compression_excess
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:45.155002+00:00
-- url     : https://prove2.me/submissions/2168fe55-e36a-4399-82bb-06d93daff7a7

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_65.hex_7d.Thm_CounterexampleCertificate_excess_numerator_pos
public import Theorems.hex_29.hex_8d.Thm_CounterexampleCertificate_compression_gap_identity

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (s : ℝ) (hs : 3 ≤ s) :
    (4 / 3 : ℝ) * (3 * s ^ 2 + 7) <
      4 * s ^ 2 + ((114 * s - 6) / (37 * s - 1)) ^ 2 +
        6 / (37 * s - 1) := by
  have hd := denominator_pos s hs
  have hn := excess_numerator_pos s hs
  have hp : 0 < 3 * (37 * s - 1) ^ 2 := by positivity
  have hg := div_pos hn hp
  rw [← compression_gap_identity s (ne_of_gt hd)] at hg
  linarith
end CounterexampleCertificate
