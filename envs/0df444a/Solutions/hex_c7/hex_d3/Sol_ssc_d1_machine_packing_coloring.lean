-- Prove2me | solution 1 for ssc_d1_machine_packing_coloring
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:09:26.793897+00:00
-- url     : https://prove2.me/submissions/00c63397-1c11-4eb9-94e8-9896d01ebfbc

import Definitions.hex_09.hex_7c.Def_SscColorMachine
import Theorems.hex_8c.hex_d5.Thm_ssc_tm_polynomial_routine

open Ssc Ssc.D1 Ssc.WordCode Ssc.StackCode

set_option maxRecDepth 7000
attribute [local irreducible] ColorMachine.external

/-- From a table of edge endpoints, compute all the vertex labels of the conditional
expectation coloring on an actual four-symbol TM, including labels of isolated vertices. -/
theorem solution :
    ∃ (states : ℕ) (solver : Machine states) (D : ℕ),0<D ∧
      ∀ {l r e k : ℕ} (ends : Fin e→Fin l×Fin r) (hk : 0<k),
        let input := (ColorMachine.request l r (PackingChoice.graph ends (ColorSweep.initial l r k))).map Ssc.bit
        let N := input.length+2
        ∃ t≤N^D,HaltsUsing solver input (fun bits=>bits=ColorMachine.response (greedyColoring ends k hk)) t (N^D) := by
  obtain ⟨q,M,D,positive,execute⟩ := ssc_tm_polynomial_routine (k:=105) ColorMachine.external.code.proc ColorMachine.external.polynomial
  refine ⟨q,M,D,positive,?_⟩
  intro l r e k ends hk
  let request := ColorMachine.request l r (PackingChoice.graph ends (ColorSweep.initial l r k))
  let input := request.map Ssc.bit
  let N := input.length+2
  have clean : Symbol.blank∉input := by
    intro hit
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hit
    cases b <;> cases eq
  obtain ⟨t,cost,tr⟩ := execute N input (by dsimp [N]; omega) (by dsimp [N]; omega) clean
  let s := initialBanks 105 input
  have raw : s 0=BinaryInput.pairs request := by rfl
  have eq := ColorMachine.result hk ends s raw
  change HaltsUsing M input (fun bits=>bits=ColorMachine.external.code.proc.result s 0) t (N^D) at tr
  rw [eq] at tr
  exact ⟨t,cost,tr⟩
