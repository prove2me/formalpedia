-- Prove2me | Theorems.hex_3a.hex_a3.Thm_StudentTeacher976_Adaptivity_uniform_selector_from_causal_teacher_on_winning_domain
-- name    : StudentTeacher976.Adaptivity.uniform_selector_from_causal_teacher_on_winning_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T15:14:25.120713+00:00
-- url     : https://prove2.me/theorems/3aa3722f-bc61-5389-8ce8-915166ba9126
-- title:
--   Uniform honest-teacher simulation needs winning only on its correctness domain
-- statement:
--   Fix a hierarchy level $i$, a faithful refutable presentation $P$ of a relation $R$, polynomial-time unary round and query functions $r,q$, and a globally uniform level-$i$ student $f$ with the published full student shape. Let $D$ be ANY set of inputs. Assume the student wins against every complete legal reply history only for inputs in $D$.
--
--   Let a level-$i$ uniform causal teacher receive the input, round, past history and current simultaneous candidate batch. On its actual interaction with the student, require only for inputs in $D$ that each reply batch have the same number of entries as the candidate batch, that every reply have the prescribed certificate width, and that each passing candidate be a genuine $R$-answer.
--
--   Then one globally clocked uniform selector is correct throughout $D$:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}\quad\forall x\in D\quad R(x,S(x)).$$
--
--   There is no decision procedure or complexity assumption for $D$. The selector's program, oracle and global polynomial clock are fixed for all binary inputs, including inputs outside $D$. Only its correctness is restricted to $D$. Teacher legality and honesty are needed only along the actual run on $D$, and the student need not win elsewhere.
--
--   This permits uniform simulation arguments to use a correctness promise without inserting an unavailable domain-membership test or strengthening local winning to global winning.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition 1.2 p.7 and §3.1 pp.20–21, Algorithm 1: polynomial-time simulation on tested inputs using available teacher replies. Derived promise-domain uniform simulation interface, with all run-legality, winning and honesty assumptions explicit; no claim that arbitrary teachers are efficient.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_from_causal_teacher_on_winning_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hwin : ∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j []))
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length → ∀ j,j<(f x t (H x t)).length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFP i S ∧ ∀ x∈domain,R x (S x) := by sorry
