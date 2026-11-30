-- Prove2me | Theorems.hex_2e.hex_39.Thm_FourBlockIP350_Main_Bridge_intmul_of_trace
-- name    : FourBlockIP350.Main.Bridge.intmul_of_trace
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:16.562131+00:00
-- url     : https://prove2.me/theorems/2e39a4c8-f25d-5214-b0ed-876f1f35ecbb
-- title:
--   Multitape Turing machines simulate Boolean stack machines in linear time
-- statement:
--   Let $M$ be a Boolean multi-stack machine: finitely many stacks over the alphabet $\{0,1\}$, a finite set of program labels, a finite set of internal states, and for every label a finite statement built from *push*, *peek*, *pop*, *load*, *branch*, *goto* and *halt*; one step of $M$ executes the whole statement of the current label. Suppose that, started with the word $s\in\{0,1\}^*$ on its input stack and all other stacks empty, $M$ reaches in exactly $t$ steps the halting configuration whose output stack holds $u$ and whose other stacks are empty.
--
--   Then there is one deterministic multitape Turing machine $P$ (in the model of Montanaro's notes: a read-only input tape holding $\triangleright s\,\#$, an output tape and work tapes, all infinite to the right) and one constant $c$, both depending only on $M$, such that for all such $s,u,t$ the machine $P$ halts on input $s$ (with empty second word) with output tape exactly $\triangleright u\,\square\square\cdots$ within
--
--   $$c\,(t+|s|+1)$$
--
--   steps.
--
--   This is the standard simulation of stacks by tapes (one work tape per stack, the head on the top cell). It turns every running-time statement proved in the Boolean stack-machine library into a running-time statement for the binary multitape model used by the machine statements of this mission.
-- source:
--   Model: A. Montanaro, Computational Complexity lecture notes (Cambridge 2012), §3.4 multitape Turing machines (the IntMul.MultitapeTM model of this mission); simulated model: Boolean multi-stack machines (Mathlib Turing.TM2 with Bool stacks) of the OpenAI polynomial-time library (Definitions.Def_QuantumMaxCutFiniteNumericRuntime). Needed for the running-time statements of Jansen–Ohnesorge–Wambsganz, A Fixed-Parameter Algorithm for 4-Block Integer Programming (STOC 2027 #350), Theorem 1.1, Theorem 2.8, Lemma 3.2, Lemma 5.1, Theorem 5.2.

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_6e.hex_3b.Def_FourBlockIP350_Main_BinaryEncoding

namespace FourBlockIP350.Main.Bridge

open OAI.MetricKMedian.Binary

theorem intmul_of_trace (M : Machine) :
    ∃ (P : IntMul.MultitapeTM) (c : ℕ), ∀ (s u : List Bool) (t : ℕ),
      Trace M.step t (M.initialCfg s) (M.finalCfg u) →
        ComputesWithin P s u (c * (t + s.length + 1)) := by sorry

end FourBlockIP350.Main.Bridge
