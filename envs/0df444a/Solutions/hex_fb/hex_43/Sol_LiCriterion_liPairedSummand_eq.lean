-- Prove2me | solution 1 for LiCriterion.liPairedSummand_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:13:52.573796+00:00
-- url     : https://prove2.me/submissions/d45212b5-2978-4811-8e29-3bba36f140b6

import Definitions.hex_74.hex_75.Def_Lc_LiCriterion_XiOrderBridge
import Definitions.hex_3f.hex_d4.Def_Lc_LiCriterion_Fidelity
import Theorems.hex_79.hex_5e.Thm_LiCriterion_liSummand_pairedZero

set_option autoImplicit false
open LiCriterion
open Complex
namespace LiCriterion
theorem _root_.solution (n : ℕ) (ρ : NontrivialZero) :
    liPairedSummand n ρ =
      (1 - (1 - 1 / ρ.val) ^ (-((n : ℤ) + 1))) + (1 - (1 - 1 / ρ.val) ^ ((n : ℤ) + 1)) := by
  rw [liPairedSummand, liSummand_pairedZero, liSummand]
end LiCriterion
