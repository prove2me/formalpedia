-- Prove2me | Theorems.hex_25.hex_08.Thm_StudentTeacher976_Adaptivity_uniform_causal_history_with_legality_only_on_refuted_rounds
-- name    : StudentTeacher976.Adaptivity.uniform_causal_history_with_legality_only_on_refuted_rounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:55:27.882914+00:00
-- url     : https://prove2.me/theorems/2508ae62-0185-52c5-80a3-b12c17148337
-- title:
--   Causal simulation requires legal replies only on fully refuted rounds
-- statement:
--   Let $P$ be a refutable presentation at hierarchy level $i$. Fix polynomial-time resource functions, a uniform globally shaped and winning student, and a causal teacher with a uniform same-level oracle realizer. Let $D$ be any semantic set of inputs.
--
--   Require one exact-width reply per actual candidate only at rounds where every actual candidate–reply test through the current round is false. No legal-reply contract is imposed on a round containing a passing test.
--
--   There is one globally clocked function $U\in\mathrm{FP}^{\Sigma_i^p}$ such that, for every $x\in D$, some positive prefix length satisfies
--
--   $$0<j\le r(|x|),\qquad U(x)=\langle x,H_j\rangle.$$
--
--   The history $H_{j-1}$ before the last included round is legal. The returned prefix contains a passing test and all tests at earlier rounds $s$ with $s+1<j$ are false; thus its first passing round is $j-1$. The final response batch may have arbitrary shape. Empty-input budgets follow the length-one resource convention.
--
--   No honesty premise is made, so a passing test is not asserted to give a valid answer for the underlying relation. The supplied certificate-width bound is needed only along the fully refuted run; the transition program's polynomial output bound controls its final response.
--
--   **Formalization Note** Tests use the published indexed-reply convention, including the empty-word default when an entry of the final response batch is missing.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniformly computable games; Section3.1 p20 disregarding already-won runs and Algorithm1 p21 stopping on success. Derived operational terminal interface with legal replies required only on fully refuted rounds. The final response uses the published total indexed-reply convention.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_history_with_legality_only_on_refuted_rounds (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s≤t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,∃ j,0<j ∧ j≤resource r x.length ∧
      U x=tup [x,tup ((H x j).map tup)] ∧
      HistoryShape (j-1) (resource q x.length) (P.refutationLength.eval x.length) (H x (j-1)) ∧
      (∃ t,t<j ∧ ∃ k,k<(f x t (H x t)).length ∧
        P.test x ((f x t (H x t)).getD k []) ((teacher x t (H x t) (f x t (H x t))).getD k [])) ∧
      ∀ s,s+1<j → ∀ k,k<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD k []) ((teacher x s (H x s) (f x s (H x s))).getD k []) := by sorry
