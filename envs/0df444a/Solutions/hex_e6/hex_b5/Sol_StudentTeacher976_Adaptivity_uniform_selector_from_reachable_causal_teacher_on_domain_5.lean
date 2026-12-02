-- Prove2me | solution 5 for StudentTeacher976.Adaptivity.uniform_selector_from_reachable_causal_teacher_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:14:56.889472+00:00
-- url     : https://prove2.me/submissions/cfc5362b-cd99-4ed2-be12-0359eef0cdad

import Theorems.hex_3a.hex_a3.Thm_StudentTeacher976_Adaptivity_uniform_selector_from_causal_teacher_on_winning_domain
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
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
    ∃ S : Word → Word,InFP i S ∧ ∀ x∈domain,R x (S x) := by
  exact uniform_selector_from_causal_teacher_on_winning_domain i P r q hr hq f hf hshape teacher domain (fun x _ K hK => hwin x K hK) hTeacher
