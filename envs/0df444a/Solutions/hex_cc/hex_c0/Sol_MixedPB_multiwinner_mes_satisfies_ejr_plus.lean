-- Prove2me | solution 1 for MixedPB.multiwinner_mes_satisfies_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:30:28.178284+00:00
-- url     : https://prove2.me/submissions/0d2f2cd1-fde9-4b89-b828-b832fc1e67c1

import Theorems.hex_ae.hex_00.Thm_MixedPB_mes_satisfies_ejr_plus
import Theorems.hex_e4.hex_cf.Thm_MixedPB_multiwinner_ejr_plus_iff_ejr_plus_up_to_one

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (α : ℝ) (hα : 0 ≤ α)
    (Pstar : Finset P)
    (h : IsCostMESOutcome I ∅ (fun _ => α * I.budget / n) Pstar) :
    MultiwinnerEJRPlus I α Pstar :=
  (multiwinner_ejr_plus_iff_ejr_plus_up_to_one I hI α Pstar).1
    (mes_satisfies_ejr_plus I α hα Pstar h)
