-- Prove2me | Theorems.hex_38.hex_36.Thm_StudentTeacher976_Adaptivity_uniform_selector_with_legality_only_on_refuted_rounds
-- name    : StudentTeacher976.Adaptivity.uniform_selector_with_legality_only_on_refuted_rounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:58:51.939751+00:00
-- url     : https://prove2.me/theorems/383625d9-a09e-54bc-bb7c-0914234a72be
-- title:
--   Uniform selectors need reply legality only in fully refuted rounds
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$. Fix polynomial-time resource functions, a uniform globally shaped and winning student, a causal teacher with a uniform same-level oracle realizer, and any semantic input domain $D$.
--
--   Require one exact-width reply per actual candidate only in rounds where every test through the current round failed. Require same-candidate honesty whenever all earlier tests failed: any current candidate passing its indexed reply must be a valid answer for $R$.
--
--   Then one globally clocked uniform selector is correct on $D$:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_i^p}\;\forall x\in D,\qquad R(x,S(x)).$$
--
--   No legal-response condition is needed for the first passing round. Honesty still applies at that round, and no contract is imposed after an earlier passing query. The input domain need not be decidable. Teacher efficiency and honesty remain explicit assumptions, not consequences of a faithful presentation.
--
--   **Formalization Note** A missing entry of the final response uses the published empty-word default. The honesty assumption concerns the same indexed test, including this case.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 uniform causal games; Section3.1 pp20–21 ignoring already-won runs and Algorithm1 stopping at success. Derived selector interface separating legality needed on refuted rounds from honesty needed at first passage, using the published total indexed-reply convention.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_selector_with_legality_only_on_refuted_rounds (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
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
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      ∀ j,j<(f x t (H x t)).length →
      P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
        R x ((f x t (H x t)).getD j [])) →
    ∃ S : Word → Word,InFP i S ∧ ∀ x∈domain,R x (S x) := by sorry
