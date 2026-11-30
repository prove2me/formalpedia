-- Prove2me | Theorems.hex_3a.hex_1b.Thm_MaoLowDegree_Counterexample_tl_dsl_sim
-- name    : MaoLowDegree.Counterexample.tl_dsl_sim
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:17:51.880893+00:00
-- url     : https://prove2.me/theorems/3a1bc39d-dcba-43d7-8b64-95061d54e4d2
-- title:
--   Compiled structured programs simulate their big-step semantics
-- statement:
--   Let $p$ be a well-formed structured bit-RAM program and let $A$ be a bit program whose code contains the compilation of $p$ at address $o$. If the big-step semantics says that $p$, started at global time $t$ in data state $d$, finishes at time $t'$ in state $d'$ (with register arithmetic modulo the address modulus of $A$ and coins read at the corresponding global times), then $t\le t'$ and running $A$ for $t'-t$ machine steps from the machine state $(o,d)$ at time $t$ reaches the machine state $(o+|p|,d')$:
--   $$\mathrm{run}_A^{\,t'-t}\big(t,(o,d)\big)=(o+|p|,\,d').$$
--
--   This is the correctness theorem of the compiler from structured programs to the bit RAM: every conditional test, loop test and backward jump costs exactly one step, as in the semantics.
-- source:
--   Mao, The Polynomial-Time Low-Degree Conjecture is False, STOC 2027 submission #509, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/509.pdf, pp.14-15 (running time on the bit RAM)

import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL

open Classical Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace MaoLowDegree.Counterexample

theorem tl_dsl_sim (A : BitProgram) (p : DSL.Stmt) (hwf : p.WF) (o : ℕ)
    (hcode : ∀ k < p.len, A.code.getD (o + k) BitInstr.halt = (p.compile o).getD k BitInstr.halt)
    (n : ℕ) (input advice : List Bool) (coins : ℕ → Bool) (t t' : ℕ) (d d' : DSL.DState)
    (h : DSL.Exec (addressModulus A n) input advice coins p t d t' d') :
    t ≤ t' ∧ DSL.runFrom A n input advice coins t (d.toBit o) (t' - t) = d'.toBit (o + p.len) := by sorry

end MaoLowDegree.Counterexample
