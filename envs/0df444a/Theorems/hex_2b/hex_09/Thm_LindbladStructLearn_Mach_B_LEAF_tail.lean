-- Prove2me | Theorems.hex_2b.hex_09.Thm_LindbladStructLearn_Mach_B_LEAF_tail
-- name    : LindbladStructLearn.Mach.B.LEAF_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:35.599555+00:00
-- url     : https://prove2.me/theorems/2b09d577-d642-4cf8-9b7f-4932ecf60e7b
-- title:
--   Leaf routine, second half: tables, coefficient pass and Möbius loop
-- statement:
--   The phases `CSB` through `MOB` of the leaf routine `LEAF2`, started from the state reached after the union-of-sites, letter-table, power-table and register set-up phases, terminate within the stated budget and leave in the accumulator the Möbius weight $\mathrm{Wt}(X)$ of the cluster $X$ of truncated moment quotients (as in the statement of `LEAF_run`). Here a *record* is the memory block describing one $k$-local Pauli term (its size, sites and letters), and $\mathrm{cpx}(a,b)=a+ib$.
--
--   **Formalization Note** This is an auxiliary lemma in the machine-level verification of the learner `prog18 k` of Supplement Theorem 5.18, defined in `Definitions.Def_LindbladStructLearn_Learner18` (which builds on `Learner13` and `Learner55`). States are configurations `MState` of the learner's machine (pointer registers `ptrs`, real registers `regs`, real memory `mem`, integer memory `intMem`). `Runs st s Q c` means that the structured statement `st`, run from `s`, terminates within `c` steps in a state satisfying `Q`; `DetRun P m s u` means that program `P` moves deterministically from `s` to `u` in `m` steps.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.18 and its proof (Section 5.5, Lemma 5.19, eqs. (5.190)–(5.199)), Algorithm 5 (p.46), Theorem 5.11: machine-level verification of the Gibbs-state learner

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18

open scoped ComplexOrder BigOperators Matrix ENNReal NNReal

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem LEAF_tail (s s4 : MState) (k l m nU : ℕ) (LC rA W BT : ℤ) (β : ℝ) (U qs : List ℤ)
    (hU : uniL s.intMem rA LC l = U) (hnUe : U.length = nU) (hqs' : qsL s.intMem LC l = qs)
    (hqget : ∀ a < l, qs[a]! = s.intMem (LC + a)) (hqmem : ∀ a < l, qs[a]! ∈ qs)
    (hmem : ∀ q ∈ qs, q + 3 * k + 2 < W)
    (hltR : ∀ t < l, ∀ x, 0 ≤ ltF s.intMem k qs U t x ∧ ltF s.intMem k qs U t x ≤ 3)
    (hTab : LindbladStructLearn.Mach.A1.Tab s.intMem) (hW : 36 ≤ W) (hLC : 0 ≤ LC ∧ LC + l ≤ W)
    (hBT : W + nU + (l + 1) * nU = BT)
    (e600 : s4.core.ptrs 600 = LC) (e601 : s4.core.ptrs 601 = l) (e605 : s4.core.ptrs 605 = nU)
    (e631 : s4.core.ptrs 631 = W + nU) (e632 : s4.core.ptrs 632 = W + nU + l * nU) (e633 : s4.core.ptrs 633 = BT)
    (e650 : s4.core.ptrs 650 = 2 ^ l) (e502 : s4.core.ptrs 502 = m) (e10 : s4.core.ptrs 10 = 0)
    (e11 : s4.core.ptrs 11 = 1) (e18 : s4.core.ptrs 18 = 3 * k + 3) (e45 : s4.core.ptrs 45 = 2)
    (e47 : s4.core.ptrs 47 = 4)
    (e634 : s4.core.ptrs 634 = BT + 2 ^ l * l) (e635 : s4.core.ptrs 635 = BT + 2 * (2 ^ l * l))
    (e636 : s4.core.ptrs 636 = BT + 2 * (2 ^ l * l) + 2 ^ l * nU)
    (e670 : s4.core.ptrs 670 = W) (e671 : s4.core.ptrs 671 = W + 2 * 2 ^ l) (e672 : s4.core.ptrs 672 = W + 4 * 2 ^ l)
    (e673 : s4.core.ptrs 673 = W + 8 * 2 ^ l) (e674 : s4.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (e675 : s4.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (e676 : s4.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (e677 : s4.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (e678 : s4.core.ptrs 678 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m)
    (e679 : s4.core.ptrs 679 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m + l * l)
    (r601 : s4.core.regs 601 = 0) (r600 : s4.core.regs 600 = β)
    (bI4 : ∀ a, a < W → s4.intMem a = s.intMem a)
    (lt2 : ∀ a < l, ∀ i < nU, s4.intMem (W + nU + a * nU + i) = ltF s.intMem k qs U a i)
    (rt2 : ∀ i < nU, s4.intMem (W + nU + l * nU + i) = rtF s.intMem k rA U i)
    (i3b : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s4.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (bM4 : ∀ a, a < W → s4.core.mem a = s.core.mem a) :
    Runs (sq [CSB, TGSG, RBL, TTB, CFB, MOB]) s4 (fun u => u.output = s4.output ∧ u.durations = s4.durations ∧
      (∀ q, q ∉ CSp → q ∉ TGSGp → q ∉ RBp → q ∉ TTp → q ∉ CFp → q ∉ MOBp → u.core.ptrs q = s4.core.ptrs q) ∧
      (∀ q, q ∉ MOBr → q ≠ 610 → q ≠ 611 → q ≠ 612 → q ≠ 613 → q ≠ 614 → q ≠ 620 → q ≠ 621 →
        u.core.regs q = s4.core.regs q) ∧
      (∀ a, (a < BT + 2 ^ l * l ∨ BT + 2 * (2 ^ l * l) + 2 ^ l * nU + 2 ^ l ≤ a) → u.intMem a = s4.intMem a) ∧
      (∀ a, (a < W ∨ W + LEAFm l m ≤ a) → u.core.mem a = s4.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) = leafVal s.intMem s.core.mem k l m β rA LC)
      ((l * (l * (nU * 15 + 12) + 8) + 8) + ((2 ^ l * (l * (l * 10 + 30) + 10) + 6) +
        ((2 ^ l * (nU * 22 + 12) + l * 12 + nU * 5 + 20) + ((2 ^ l * (nU * 14 + 30) + 6) + ((l * 18 + 6) +
        (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6)))))) := by sorry
end LindbladStructLearn.Mach.B
