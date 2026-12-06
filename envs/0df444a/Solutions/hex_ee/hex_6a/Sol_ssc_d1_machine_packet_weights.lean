-- Prove2me | solution 1 for ssc_d1_machine_packet_weights
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:29.832027+00:00
-- url     : https://prove2.me/submissions/64e54d71-5451-42b3-84fe-a5568ec66a61

import Definitions.hex_99.hex_6a.Def_SscPacketScalarMachine
import Theorems.hex_60.hex_23.Thm_ssc_tm_binary_function
import Theorems.hex_d1.hex_13.Thm_ssc_d1_residue_arithmetic
import Theorems.hex_bc.hex_16.Thm_ssc_d1_tower_arithmetic
import Theorems.hex_8c.hex_80.Thm_ssc_d1_integral_port
import Theorems.hex_31.hex_03.Thm_ssc_d1_grid_coefficients

open Ssc Ssc.D1

theorem solution :
    ∃ (states : ℕ) (M : Machine states) (D : ℕ),0<D ∧ ∀ (l r n a H d k p : ℕ)
      (colors : Coloring l r (64^a)) (place : Fin n→(Fin H×Labels a 64)×Fin (2^a)) (i : Fin a) (w : Fin (d+1)→Bool)
      (h : Grid a) (z : SampleBlock d k (p+1)) (e j : Fin n) (t : Tile (Fin H×Labels a 64) i.val) (b : ℕ),
      let input := (PacketScalarMachine.input colors place i w h z e j t b).map Ssc.bit
      ∃ steps≤(input.length+2)^D,HaltsUsing M input (fun out=>out=PacketScalarMachine.output place i w h z e j t b)
        steps ((input.length+2)^D) := by
  let sound : BinaryMagnitude.Sound := fun p=>ssc_d1_residue_arithmetic p _
  let f := fun raw=>PacketScalarMachine.entries (PacketScalarMachine.raw raw)
  let F : WordCode.WordFunction.Routine (fun s : WordCode.Store 1=>f (s 0)) := PacketScalarMachine.machine sound
  obtain ⟨q,M,D,pos,run⟩ := ssc_tm_binary_function (f:=f) F
  refine ⟨q,M,D,pos,?_⟩
  intro l r n a H d k p colors place i w h z e j t b
  have ok : PacketWeights.Integral a := fun c h r=>GridSample.gridOdd c h r (integralPortShift c h (some r))
    ((ssc_d1_grid_coefficients c h r).trans (ssc_d1_integral_port c h r).symm)
  have execution := run (PacketScalarMachine.input colors place i w h z e j t b)
  dsimp only [f] at execution
  rw [PacketScalarMachine.correct colors place i w h z e j t b ssc_d1_tower_arithmetic ok] at execution
  exact execution
