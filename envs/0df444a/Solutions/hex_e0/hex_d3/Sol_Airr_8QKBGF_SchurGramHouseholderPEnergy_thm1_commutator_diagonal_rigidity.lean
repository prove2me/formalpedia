-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm1_commutator_diagonal_rigidity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:57:31.233238+00:00
-- url     : https://prove2.me/submissions/40c25e29-f4b6-42e5-8b8d-7f69cce6a9be

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF
import Theorems.hex_88.hex_b0.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_scale_left
import Theorems.hex_9c.hex_c5.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_dotFin_zero_left
import Theorems.hex_2f.hex_2e.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_thm1_commutator_zero_leakage_coord

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution {d : Nat}
    (a b c : Fin d → Int)
    (horth : dotFin (fun r => a r + c r) b = 0)
    (hcomm : ∀ r s : Fin d, (a r - c r) * b s = (a s - c s) * b r) :
    (normSqFin a - normSqFin c) * normSqFin b = 0 := by
  have h1 : (normSqFin a - normSqFin c) * normSqFin b =
      dotFin (fun s => (normSqFin a - normSqFin c) * b s) b := by
    unfold normSqFin; rw [dotFin_scale_left]
  rw [h1]
  have hz : (fun s => (normSqFin a - normSqFin c) * b s) = (fun _ => 0) := by
    funext s
    exact thm1_commutator_zero_leakage_coord a b c horth hcomm s
  rw [hz, dotFin_zero_left]
