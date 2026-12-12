-- Prove2me | Theorems.hex_2e.hex_3e.Thm_PvsNP_WitnessGeneration_explicit_enumeration_delay_through_nine
-- name    : PvsNP.WitnessGeneration.explicit_enumeration_delay_through_nine
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T06:45:14.462029+00:00
-- url     : https://prove2.me/theorems/2e3ea9f6-2aa0-570f-88a7-e3920d6bbbea
-- title:
--   A finite enumeration with 2^148 trials exhibits delay through exponent nine
-- statement:
--   In the finite witness-enumeration experiment there is one instance on which the delay inequality holds exactly for exponents zero through nine, with no work-tape or advice restriction beyond the experiment's own indices.
--
--   Write $[z]$ for the self-delimiting frame that encodes each bit $b$ as $1b$ and ends in a zero. For an index $i$, let $b(i)$ be its binary digits from low to high with the last digit removed, using the empty word for zero.
--
--   There exists a 72-bit $x$ with the following properties. Fix $B=44$, $T=2^{74}$ and $w=[x]1^B$, of length 189. Let $A$ consist of all binary strings $y$ of length at most $B$ such that the verifier decoded from the first frame of $x$ halts within $B$ steps on $[x]y$ with output the single symbol one.
--
--   For all $i,j<T$, run the machine decoded from $b(i)$ on $[w]b(j)$ for $T$ steps. Retain halted outputs, converting each symbol equal to one to a one bit and every other symbol to a zero bit. Let $s$ count the distinct members of $A$ obtained in this way. Then
--   $$
--   74\le s\le 98,\qquad |A|\ge 2^{44}.
--   $$
--   For every natural $k$,
--   $$
--    (|x|+2\le s<|A|\ \land\ (|w|+2+s)^k<T)\quad\Longleftrightarrow\quad k\le 9.
--   $$
--
--   This is a bounded case of the enumeration question. It leaves open the existence of other instances for unbounded exponents.
-- source:
--   Original quantitative lemma for the open experiment https://prove2.me/theorems/252d134f-3990-55cf-b7f3-b2d9be149610 . Local proof PvsNP.RawCost.range_nine and PvsNP.RawCost.experiment_nine, with the noncanonical code analysis in PvsNP.RawCost.shape. No conjecture or unproved theorem is used.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.explicit_enumeration_delay_through_nine :
    ∃ x : List Bool,
      let B := 44
      let T : ℕ := 2^74
      let w := frame x ++ List.replicate B true
      let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
        ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
      let outputs := (((Finset.range T ×ˢ Finset.range T).filter
        (fun p => (run p).2 = true)).image
          (fun p => (run p).1.map (fun a => decide (a = 1))))
      let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
        (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true))
      let s := (answers ∩ outputs).card
      x.length = 72 ∧ w.length = 189 ∧ 74 ≤ s ∧ s ≤ 98 ∧ 2^44 ≤ answers.card ∧
        ∀ k : ℕ, (x.length+2 ≤ s ∧ s < answers.card ∧ (w.length+2+s)^k < T) ↔ k ≤ 9 := by sorry
