-- Prove2me | solution 1 for LeanNeuro.Neurons.LIF.le_run
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:53:21.492999+00:00
-- url     : https://prove2.me/submissions/07d4f91d-c8d1-401f-898b-2bc0b011c487

import Definitions.hex_06.hex_cf.Def_LeanNeuro_EmulationModels
import Mathlib.Tactic.Ring

open LeanNeuro.Neurons

theorem solution {α : Type*} [CommRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (p : LIFParams α) {lower voltage : α} (inputs : List α)
    (hv : lower ≤ voltage) (hu : ∀ drive ∈ inputs, lower ≤ drive)
    (hr : lower ≤ p.reset) : lower ≤ LIF.run p voltage inputs := by
  have hstep : ∀ v u : α, lower ≤ v → lower ≤ u → lower ≤ LIF.step p v u := by
    intro v u hv hu
    unfold LIF.step
    split
    · exact hr
    · unfold Leaky.step
      have ha : 0 ≤ p.membrane.decay := p.membrane.decay_nonneg
      have hb : 0 ≤ 1 - p.membrane.decay := sub_nonneg.mpr p.membrane.decay_le_one
      calc
        lower = p.membrane.decay * lower + (1 - p.membrane.decay) * lower := by ring
        _ ≤ p.membrane.decay * v + (1 - p.membrane.decay) * u :=
          add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hu hb)
  induction inputs generalizing voltage with
  | nil => exact hv
  | cons drive inputs ih =>
      apply ih
      · exact hstep voltage drive hv (hu drive (by simp))
      · intro d hd
        exact hu d (List.mem_cons_of_mem drive hd)
