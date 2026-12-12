-- Prove2me | Theorems.hex_37.hex_bd.Thm_PvsNP_WitnessGeneration_finite_description_time_gap
-- name    : PvsNP.WitnessGeneration.finite_description_time_gap
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-12T05:45:19.136538+00:00
-- url     : https://prove2.me/theorems/37bd4490-9c3f-5b5b-b726-20961720df3f
-- title:
--   A finite gap between verifying a witness and generating it with a short program
-- statement:
--   The question asks for a finite example separating verification from generation at each prescribed exponent. All the machines below are native multitape descriptions, with their fixed binary encoding $e$. A frame $[u]$ tags each bit with a leading one and ends with a zero. Juxtaposition means concatenation.
--
--   For a binary word $x$ and a natural number $B$, decode the first frame of $x$ as a verifier $V_x$ using the total native decoder. The set of acceptable answers is
--
--   $$
--   S(x,B)=\{y:|y|\le B,\ V_x([x]y)\text{ halts within }B\text{ steps with output }[1]_{\rm out}\}.
--   $$
--
--   Here the output denotes the single symbol one. The verifier sees the entire word $x$, including its own description. The generator receives the instance $w=[x]1^B$ in a frame followed by arbitrary binary advice $a$. Put $n=|w|+2$.
--
--   Is it true that for every natural number $k$ there exist $x,B$ with $S(x,B)$ nonempty and the following property? For every $y\in S(x,B)$ and every program $M$ and advice $a$ satisfying
--
--   $$
--   |e(M)|+|a| < k\lfloor \log_2 n\rfloor ,
--   $$
--
--   the computation $M([w]a)$ does not halt with output $y$ within $n^k$ steps.
--
--   The program and advice can depend on the individual instance and the desired output. The length charge is their sum. At fixed $k,x,B$ the condition can be checked by finite enumeration. The unresolved part is finding instances for unbounded $k$. This criterion is equivalent to the separation of $\mathbf P$ and $\mathbf{NP}$ in the mission's model.
-- source:
--   Original formulation for the Prove2Me mission P vs NP, https://prove2.me/theorems/e5057ff7-f9b2-4abc-a48d-e64d71a0bfc7 . The precise local statement is PvsNP.HornFast.WitnessGap, with both implications proved in PvsNP.HornFast.witness_gap_iff. The bounded generator model adapts the short-program construction of submission d3499187-9ecb-4835-8665-923eb6790abe at https://prove2.me/theorems/2fb61173-43a7-5a8d-bb1e-9f3bef59d50b . The source theorem does not claim this open lower bound.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.finite_description_time_gap :
    ∀ k : ℕ, ∃ (x : List Bool) (B : ℕ),
      let w := frame x ++ List.replicate B true
      let n := w.length + 2
      let accepts := fun y : List Bool =>
        y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true)
      (∃ y, accepts y) ∧
        ∀ y, accepts y → ∀ (M : Desc) (a : List Bool) (t : ℕ),
          (eDesc M).length + a.length < k * n.log2 → t ≤ n^k →
          simulate M ((frame w ++ a).map Bool.toNat) t ≠ (y.map Bool.toNat,true) := by sorry
