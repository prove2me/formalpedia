-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.parallel_batch_validity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:10.416498+00:00
-- url     : https://prove2.me/submissions/8ba0aa6a-83d7-449f-9750-8994619726ba

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section
set_option autoImplicit false
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (x : Word) (C : ℕ → Word) (q : ℕ) :
    (∀ B : List Word,B.length=q →
      (∀ z∈B,z.length=P.refutationLength.eval x.length) →
      ∃ j,j<q ∧ P.test x (C j) (B.getD j [])) ↔
      ∃ j,j<q ∧ R x (C j) := by
  classical
  constructor
  · intro h
    by_contra hn
    have hbad (j : Fin q) : ∃ z : Word,z.length=P.refutationLength.eval x.length ∧
        ¬P.test x (C j.val) z := by
      have hnot : ¬R x (C j.val) := fun hR => hn ⟨j.val,j.isLt,hR⟩
      have ht := mt (P.represents x (C j.val)).mpr hnot
      push_neg at ht
      exact ht
    choose Z hlen hbad using hbad
    have hw : ∀ z∈List.ofFn Z,z.length=P.refutationLength.eval x.length := by
      intro z hz
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      exact hlen j
    obtain ⟨j,hj,hpass⟩ := h (List.ofFn Z) (by simp) hw
    have he : (List.ofFn Z).getD j []=Z ⟨j,hj⟩ := by
      rw [List.getD_eq_getElem _ _ (by simpa)]
      simp
    exact hbad ⟨j,hj⟩ (by rwa [he] at hpass)
  · rintro ⟨j,hj,hR⟩ B hlen hwidth
    have hjB : j<B.length := by omega
    have hz : (B.getD j []).length=P.refutationLength.eval x.length := by
      apply hwidth
      rw [List.getD_eq_getElem B [] hjB]
      exact List.getElem_mem _
    exact ⟨j,hj,(P.represents x (C j)).mp hR _ hz⟩
end
