-- Prove2me | solution 1 for MixedPB.mes_satisfies_ejr1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:28:47.278101+00:00
-- url     : https://prove2.me/submissions/46e64cea-093a-4259-b4a1-17bcbdc66172

import Theorems.hex_ae.hex_00.Thm_MixedPB_mes_satisfies_ejr_plus
import Theorems.hex_2a.hex_68.Thm_MixedPB_ejr_plus_implies_ejr1

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) (Pstar : Finset P)
    (h : IsCostMESOutcome I ∅ (fun _ => α * I.budget / n) Pstar) :
    EJR1 I α Pstar :=
  ejr_plus_implies_ejr1 I α Pstar (mes_satisfies_ejr_plus I α hα Pstar h)
