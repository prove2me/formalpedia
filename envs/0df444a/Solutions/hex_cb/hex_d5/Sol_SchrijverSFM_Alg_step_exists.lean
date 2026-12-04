-- Prove2me | solution 1 for SchrijverSFM.Alg.step_exists
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T06:32:17.377477+00:00
-- url     : https://prove2.me/submissions/23e6d01f-41bc-4577-ba15-81a57dd94953

import Mathlib
import Definitions.hex_a3.hex_46.Def_SchrijverSFM_Alg_Setting
import Theorems.hex_20.hex_f6.Thm_SchrijverSFM_Alg_schrijver_algorithm
namespace SchrijverSFM.Alg

open NonmonotoneSubmod.Shared

theorem _root_.solution {n : ℕ} (f : Finset (Fin n) → ℝ) (hsub : Submodular f)
    (hf0 : f ∅ = 0) (S : State n) (hS : Valid S) (h2 : ¬ caseOne f S) :
    ∃ S' : State n, Step f S S' := by
  first
  | exact ((((((SchrijverSFM.Alg.schrijver_algorithm f hsub hf0)).2).1 S) hS) h2)
  | (intros; exact ((((((SchrijverSFM.Alg.schrijver_algorithm f hsub hf0)).2).1 S) hS) h2))
  | (apply SchrijverSFM.Alg.schrijver_algorithm <;> first | assumption | infer_instance)
end SchrijverSFM.Alg
