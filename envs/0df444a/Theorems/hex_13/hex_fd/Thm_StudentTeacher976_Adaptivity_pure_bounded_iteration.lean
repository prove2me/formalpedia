-- Prove2me | Theorems.hex_13.hex_fd.Thm_StudentTeacher976_Adaptivity_pure_bounded_iteration
-- name    : StudentTeacher976.Adaptivity.pure_bounded_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:44.670679+00:00
-- url     : https://prove2.me/theorems/13fd5f6f-2b81-5641-90a2-2c027552861a
-- title:
--   Polynomially bounded pure iteration is polynomial-time
-- statement:
--   Let $A$ be a state type with an injective bit encoding $e$, and let $F:A\to A$ be pure polynomial-time computable with respect to that encoding. Suppose a pure polynomial-time preparation routine maps each input word $x$ to a pair $(t(x),s_0(x))$, using unary encoding for the iteration count and $e$ for the initial state. Fix one polynomial $B$ satisfying
--
--   $$
--   \forall x\;\forall j\le t(x),\qquad
--   |e(F^j(s_0(x)))|\le B(|x|).
--   $$
--
--   Then the complete iterated function is pure polynomial-time computable:
--
--   $$
--   x\longmapsto F^{t(x)}(s_0(x)).
--   $$
--
--   The program and its polynomial bounds are fixed before all inputs. The zero-iteration case is included. The encoded state bound is an explicit hypothesis, and the unary count is part of the polynomial-time preparation output.
--
--   This is the bounded-iteration closure used in polynomial-time computational simulations. It permits pure configuration and transcript simulations to be analyzed directly while retaining the necessary bound on intermediate encoded values.
-- source:
--   Daniel Gottesman, CMSC858L Quantum Complexity, Spring2023, Notes Lecture9 Oracles, https://www.cs.umd.edu/class/spring2023/cmsc858L/Notes-lecture9.pdf, §9.4 p4, polynomial repetition and substitution cost argument; explicit encoded-state bounded-iteration form. Computational simulation lemma used for Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and §3.1 Algorithm1 p21.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM

theorem StudentTeacher976.Adaptivity.pure_bounded_iteration (α : Type) (enc : α ↪ List Bool) (f : α → α)
    (hf : ComputableTidilyInPolyTime f enc enc)
    (prep : Word → ℕ × α)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary enc))
    (B : Polynomial ℕ)
    (hsize : ∀ x : Word, ∀ j≤(prep x).1,
      (enc ((f^[j]) (prep x).2)).length≤B.eval x.length) :
    ComputableTidilyInPolyTime
      (fun x : Word => (f^[(prep x).1]) (prep x).2) encBits enc := by sorry
