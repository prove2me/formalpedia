-- Prove2me | Theorems.hex_41.hex_d7.Thm_CatalyticNC2_l1_prim_base
-- name    : CatalyticNC2.l1_prim_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:39:29.945274+00:00
-- url     : https://prove2.me/theorems/41d78f61-72bf-5e00-97bd-2fcd43ac6935
-- title:
--   A register program for the direct input scan
-- statement:
--   This is the contract of the part of the core program that implements slab $0$: adding the round-$0$ gate values into the first buffer.
--
--   The register language is the one used by the platform's catalytic matching development, with $512$ registers holding numbers below $2^w$, a read-only input head, a head on the catalytic tape and an output.
--
--   There are a program and constants $c,k$ such that, from every state satisfying the standing conditions for an input $p\cdot\operatorname{enc}(I)$ of length $n$ with $I$ valid, slab depth $b\ge1$ and $L$ slabs, the program terminates within $\bigl((L+1)\,n\,2^b\bigr)^k$ steps in a state that again satisfies the standing conditions and implements the primitive operation $\mathsf{base}$: in the memory stored on the tape, the buffer of slab $1$ has received, for every gate, the bit that the gate holds in round $0$ (its input bit for an input gate, its constant for a constant gate, and $0$ for an operation gate); every other buffer, every bank and every unused cell is unchanged, as are the tape length, the output and the registers numbered below $64$.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 9, proof of Theorem 1, "Recursive slab oracles and accounting" (slab 0 implemented by a direct input scan)

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_b5.hex_5d.Def_CatalyticNC2_Trace
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_d9.hex_f3.Def_CatalyticNC2_PrimSpec

namespace CatalyticNC2

theorem l1_prim_base :
    ∃ (P : CatalyticMatching.Impl.Prog CatalyticMatching.Impl.NR) (c k : ℕ),
      ∀ (pre : List Bool) (I : Instance), I.Valid →
        ∀ (b L w : ℕ), 1 ≤ b →
          ∀ (ord : Finset (Fin (2 ^ (b + 1) - 1)) → ℕ → Fin (2 ^ (b + 1) - 1))
            (s : CatalyticMatching.Impl.St CatalyticMatching.Impl.NR),
            CoreState pre I b L w c s →
            CatalyticMatching.Impl.Terminates (pre ++ I.encode) w P s
              (fun s' => PrimPost I b L ord .base s s' ∧ CoreState pre I b L w c s')
              (((L + 1) * (pre ++ I.encode).length * 2 ^ b) ^ k) := by sorry

end CatalyticNC2
