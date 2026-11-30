-- Prove2me | Theorems.hex_0e.hex_0d.Thm_CoordBoundaries_Throughput_LaxBridge_ramPolytime_computable
-- name    : CoordBoundaries.Throughput.LaxBridge.ramPolytime_computable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:38:42.392146+00:00
-- url     : https://prove2.me/theorems/0e0dd09d-d321-54ef-998e-f3979e2fd46e
-- title:
--   Polynomial-time word-RAM functions are polynomial-time Turing computable
-- statement:
--   Let $f:\mathbb N^*\to\mathbb N^*$ be a function on finite lists of natural numbers that is computed by a finite word-RAM program in the sense of `Lax759944.RamPolytime.RamPolytime`: there is a program $P$ and polynomials $w,t$ such that on every input $x$, $P$ halts within $t(|x|)$ steps using words of $w(|x|)$ bits and outputs $f(x)$, where $|x|$ is the length of the canonical binary encoding of $x$.
--
--   Then $f$ is computable in polynomial time by a multi-tape Turing machine in the sense of Complexitylib:
--
--   $$\mathrm{ComputableInPolyTime}\bigl(f,\ \mathrm{encList}\ \mathrm{encNat},\ \mathrm{encList}\ \mathrm{encNat}\bigr).$$
--
--   This is the standard simulation of a polynomially bounded word RAM by a Turing machine: each RAM step changes a word of polynomially many bits, so the whole machine state after $k$ steps has polynomial size, and one step is a polynomial-time function of the state. It links the platform's word-RAM algorithms (for instance the exact linear-programming solver `Lax109476Proofs.RamUniformSolver.exists_exact_polynomial_time_solver`) to the Turing-machine notion of polynomial time.
--
--   **Formalization Note** The proof simulates the RAM by a pure step function on a padded state and iterates it a polynomial number of times, using Complexitylib's bounded-growth iteration lemma.
-- source:
--   Standard RAM–TM simulation (e.g. Papadimitriou, Computational Complexity, Thm 2.5); used for the exact LP step of Tong–Xu, Coordinating Boundaries (arXiv 2025), §3–4.

import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits

open Turing Turing.MultiTapeTM

theorem CoordBoundaries.Throughput.LaxBridge.ramPolytime_computable (f : List ℕ → List ℕ)
    (hf : Lax759944.RamPolytime.RamPolytime f) :
    ComputableInPolyTime f (encList encNat) (encList encNat) := by sorry
