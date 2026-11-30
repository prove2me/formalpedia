-- Prove2me | Theorems.hex_36.hex_fa.Thm_StudentTeacher976_Adaptivity_uniform_stopped_causal_history_on_domain
-- name    : StudentTeacher976.Adaptivity.uniform_stopped_causal_history_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:21:44.508429+00:00
-- url     : https://prove2.me/theorems/36fabcdf-7553-57f3-aa9e-78145f003064
-- title:
--   Uniform causal simulation stops at first passage using only preterminal legality
-- statement:
--   Let $P$ be a refutable presentation at hierarchy level $i$. Fix polynomial-time round and query functions, a uniform student of the prescribed shape that wins against every complete legal history, and a causal teacher with a uniform same-level oracle realizer. Let $D$ be any set of inputs, without a decidability requirement.
--
--   On inputs in $D$, require one reply per current candidate and the presentation's exact reply width only at rounds where every earlier actual candidate–reply test failed. No contract is required after a passing round.
--
--   Then one globally clocked function $U\in\mathrm{FP}^{\Sigma_i^p}$ computes, on each $x\in D$, the canonical encoding of an actual history prefix $H_j$ satisfying
--
--   $$j\le r(|x|),\qquad U(x)=\langle x,H_j\rangle.$$
--
--   This prefix has the prescribed legal reply shape, contains a passing query at some round $t<j$, and every test at every round $s$ with $s+1<j$ is false. Thus it ends immediately after the first passing round. Empty-input budgets follow the length-one resource convention.
--
--   The teacher's later replies need not remain legal. A passing test is not asserted to give a valid answer for the underlying relation: no honesty assumption is made. This interface realizes the source's instruction to stop simulations at success while retaining a single polynomial clock on all raw inputs.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform causal games; Section3.1 pp20–21 treatment of runs already won and Algorithm1 stopping on a valid witness. Derived operational realization on a semantic domain; teacher computability and preterminal legality are explicit hypotheses.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_stopped_causal_history_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,∃ j,j≤resource r x.length ∧
      U x=tup [x,tup ((H x j).map tup)] ∧
      HistoryShape j (resource q x.length) (P.refutationLength.eval x.length) (H x j) ∧
      (∃ t,t<j ∧ ∃ k,k<(f x t (H x t)).length ∧
        P.test x ((f x t (H x t)).getD k []) ((teacher x t (H x t) (f x t (H x t))).getD k [])) ∧
      ∀ s,s+1<j → ∀ k,k<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD k []) ((teacher x s (H x s) (f x s (H x s))).getD k []) := by sorry
