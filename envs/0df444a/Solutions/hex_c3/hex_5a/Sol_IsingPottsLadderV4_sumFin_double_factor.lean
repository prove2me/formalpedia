-- Prove2me | solution 1 for IsingPottsLadderV4.sumFin_double_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:42:18.459832+00:00
-- url     : https://prove2.me/submissions/7a5b6515-323b-41f4-8b81-cef7242c8b0d

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_d4.hex_ac.Thm_IsingPottsLadderV4_sumFin_add
import Theorems.hex_87.hex_ce.Thm_IsingPottsLadderV4_sumFin_scale

open IsingPottsLadderV4

theorem solution (f g : Nat → Int) (m : Nat) :
    sumFin (fun i => sumFin (fun j => f i * g j) m) m = sumFin f m * sumFin g m := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have hsplit : sumFin (fun i => sumFin (fun j => f i * g j) (m + 1)) m =
        sumFin (fun i => sumFin (fun j => f i * g j) m) m +
        sumFin (fun i => f i * g m) m := by
      have hfun : (fun i => sumFin (fun j => f i * g j) (m + 1)) =
          (fun i => sumFin (fun j => f i * g j) m + f i * g m) := rfl
      rw [hfun, sumFin_add]
    rw [sumFin, hsplit, ih]
    have hr1 : sumFin (fun i => f i * g m) m = sumFin f m * g m := by
      have : (fun i => f i * g m) = (fun i => g m * f i) := funext (fun i => by grind)
      rw [this, sumFin_scale]; grind
    have hr2 : sumFin (fun j => f m * g j) (m + 1) = f m * sumFin g m + f m * g m := by
      rw [sumFin, sumFin_scale]
    rw [hr1, hr2]; simp only [sumFin]; grind
