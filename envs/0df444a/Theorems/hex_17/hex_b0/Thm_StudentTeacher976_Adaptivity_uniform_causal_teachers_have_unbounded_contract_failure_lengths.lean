-- Prove2me | Theorems.hex_17.hex_b0.Thm_StudentTeacher976_Adaptivity_uniform_causal_teachers_have_unbounded_contract_failure_lengths
-- name    : StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_contract_failure_lengths
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T16:59:39.207489+00:00
-- url     : https://prove2.me/theorems/17b0435a-f6f4-542d-afb5-7611a3f0e325
-- title:
--   Uniform causal teachers for selector-hard search fail contracts at unbounded lengths
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$, and assume that $R$ has no uniform selector in $\mathrm{FP}^{\Sigma_i^p}$. Fix polynomial-time round and query functions and a uniform student of the prescribed shape that wins against every legal complete reply history. Let a causal teacher have a uniform level-$i$ oracle realizer; its inputs include the original input, round number, preceding reply history and current candidate batch.
--
--   Call an input good when this actual run satisfies two contracts throughout its round budget: each candidate receives one reply of the presentation's exact certificate width, and every candidate passing its corresponding reply is a valid answer for $R$.
--
--   Then failures of these combined contracts occur at arbitrarily large positive input lengths:
--
--   $$\forall N\;\exists x:\qquad 0<|x|,\quad N\le |x|,\quad x\text{ is not good}.$$
--
--   Either contract may fail. No claim about the number of failures at one length is made. This gives an obstruction to efficient honest teacher simulation under the explicit uniform selector-hardness premise; it places no computational restriction on teachers in the definition of the search-relation class.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal winning students; Section3.1 pp20–21 actual teacher simulation; AppendixA pp39–40 sufficiently large lengths and finite exceptions. Derived uniform actual-run obstruction using domain-restricted selector extraction and finite-input repair. The absence of a uniform selector is an explicit hypothesis.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_teachers_have_unbounded_contract_failure_lengths (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFP i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length → ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ N : ℕ,∃ x : Word,0<x.length ∧ N≤x.length ∧ ¬ Good x := by sorry
