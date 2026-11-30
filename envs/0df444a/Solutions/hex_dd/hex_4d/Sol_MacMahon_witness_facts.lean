-- Prove2me | solution 1 for MacMahon.witness_facts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:30:44.571705+00:00
-- url     : https://prove2.me/submissions/1f07e1c2-8a46-41a6-a959-63a76572a34e

module
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_04.hex_94.Def_MacMahon_WitnessData
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon
theorem _root_.solution : ∀ b : Fin 10, ∀ i j : Label, i ≠ j →
    Function.Injective (witness b i j) ∧ ∀ k : Slot,
      winner b (witness b i j k) = 1 ∧
      HasCorner (witness b i j k) (cornerAt i j k) := by decide +kernel
end MacMahon
