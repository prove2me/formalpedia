-- Prove2me | solution 1 for ssc_circuit_entry_parse
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:38.343434+00:00
-- url     : https://prove2.me/submissions/112464cd-98df-40a9-baf6-2a3ba92a26f1

import Definitions.hex_da.hex_f8.Def_SscNetworkReader
open Ssc Ssc.D1 Ssc.PortReadFacts

private theorem symbols (w : List Symbol) : Reader.readSymbols (w.flatMap symbolBits)=some w := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [symbolBits,Reader.readSymbols,ih]

private theorem gateRead (g : Gate) (t : List Symbol) : Reader.gate (g.encode++t)=some (g,t) := by
  cases g <;> simp [Gate.encode,Reader.gate,List.append_assoc,unaryRead,bitRead]

private theorem entryRead (g : Ssc.Entry) (t : List Symbol) : Reader.entry (g.encode++t)=some (g,t) := by
  cases g with
  | equal => rfl
  | gates prog =>
    have h := manyRead Reader.gate Gate.encode id gateRead prog t
    simp [Ssc.Entry.encode,encodeCircuit,Reader.entry,List.append_assoc,unaryRead,h]

theorem solution (g : Ssc.Entry) (tail : List Ssc.Symbol) :
    Ssc.D1.Reader.readSymbols (g.encode.flatMap Ssc.symbolBits)=some g.encode ∧
    Ssc.D1.Reader.entry (g.encode++tail)=some (g,tail) := by
  exact ⟨symbols _,entryRead _ _⟩
