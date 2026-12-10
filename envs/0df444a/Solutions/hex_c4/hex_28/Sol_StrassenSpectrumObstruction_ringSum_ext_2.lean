-- Prove2me | solution 2 for StrassenSpectrumObstruction.ringSum_ext
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:44:04.906815+00:00
-- url     : https://prove2.me/submissions/89f59e89-3a93-49ed-a1e4-10cad07b5a63

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) :
    ∀ (n : Nat) (f g : Fin n → K), (∀ i, f i = g i) → ringSum R n f = ringSum R n g := by
  intro n f g h
  have : f = g := funext h
  rw [this]
