-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.causal_honest_teacher_run_has_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T14:58:34.835518+00:00
-- url     : https://prove2.me/submissions/afa933f9-65d1-47ed-84de-96f6bbd3dd9b

import Theorems.hex_23.hex_ad.Thm_StudentTeacher976_Adaptivity_causal_legal_teacher_run_has_passing_query

set_option autoImplicit false

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hwidth : ∀ x t past C,(teacher x t past C).length=C.length ∧
      ∀ z∈teacher x t past C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x t past C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x t past C).getD j [])) →
      ∃ y∈C,R x y) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    ∃ t,t<resource r x.length ∧ ∃ y∈f x t (H t),R x y  := by
  dsimp only
  let H : ℕ → List (List Word) := Nat.rec []
    (fun t past => past ++ [teacher x t past (f x t past)])
  change ∃ t,t<resource r x.length ∧ ∃ y∈f x t (H t),R x y
  obtain ⟨t,ht,j,hjq,hjC,hpass⟩ := causal_legal_teacher_run_has_passing_query P r q f
    hshape hwin teacher x (by intro t ht;exact hwidth x t (H t) (f x t (H t)))
  obtain ⟨y,hy,hRy⟩ := hsound x t (H t) (f x t (H t)) ⟨j,hjC,hpass⟩
  exact ⟨t,ht,y,hy,hRy⟩
end
