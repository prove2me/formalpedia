-- Prove2me | solution 1 for GreedyUniformity.two_mul_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:40:45.058224+00:00
-- url     : https://prove2.me/submissions/a80e2be5-9b26-4f88-98cb-daafb3731574

module
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
public import Mathlib.Analysis.Asymptotics.Defs
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution {k : ℕ} (hk : 0 < k) :
    2 * k ≤ 2 ^ k := by
  cases k with
  | zero => omega
  | succ n =>
      induction n with
      | zero => norm_num
      | succ n ih =>
          have htwo : 2 ≤ 2 ^ (n + 1) := by
            have h := mixedSpider_nat_lt_two_pow (n + 1)
            omega
          rw [pow_succ]
          omega
end GreedyUniformity
