-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.terminal_round_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:48:11.690157+00:00
-- url     : https://prove2.me/submissions/62544e59-3d60-44e3-bd87-47461d8fc401

import Theorems.hex_df.hex_52.Thm_StudentTeacher976_Adaptivity_parallel_batch_validity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SemanticTeacherRun
open QAdvFew.PoQOracle
theorem terminal_completion {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (r q : ℕ → ℕ)
    (hwin : StudentWins P r q f) (x : Word) (H : List (List Word))
    (hH : HistoryShape H.length (resource q x.length)
      (P.refutationLength.eval x.length) H)
    (hlen : H.length + 1 = resource r x.length)
    (hbad : ∀ t < H.length, ∀ j < resource q x.length,
      ¬ P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) :
    ∃ j, j < resource q x.length ∧ R x ((f x H.length H).getD j []) := by
  apply (parallel_batch_validity P x (fun j => (f x H.length H).getD j [])
    (resource q x.length)).mp
  intro B hBlen hBwidth
  have hshape : HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) (H++[B]) := by
    refine ⟨by simpa using hlen,?_⟩
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hH.2 C hC
    · have he : C=B := List.mem_singleton.mp hC
      subst C
      exact ⟨hBlen,hBwidth⟩
  obtain ⟨t,ht,j,hj,hgood⟩ := hwin x (H++[B]) hshape
  have htlast : t=H.length := by
    by_contra hn
    have hlt : t<H.length := by omega
    rw [List.take_append_of_le_length hlt.le,
      List.getD_append H [B] [] t hlt] at hgood
    exact hbad t hlt j hj hgood
  subst t
  have htake : (H++[B]).take H.length=H := by simp
  have hget : (H++[B]).getD H.length []=B := by
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  rw [htake,hget] at hgood
  exact ⟨j,hj,hgood⟩
end StudentTeacher976.Adaptivity.SemanticTeacherRun
end

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SemanticTeacherRun

/-- Exact last-round characterization of a winning game. Prefixes need not
exist with all replies refuting their candidates; the implication retains
that hypothesis rather than assuming such a prefix can always be extended. -/
theorem wins_iff_terminal {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (r q : ℕ → ℕ)
    (hrpos : ∀ n, 0 < resource r n) :
    StudentWins P r q f ↔
      ∀ (x : Word) (H : List (List Word)),
        HistoryShape H.length (resource q x.length)
          (P.refutationLength.eval x.length) H →
        H.length + 1 = resource r x.length →
        (∀ t < H.length, ∀ j < resource q x.length,
          ¬ P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) →
        ∃ j, j < resource q x.length ∧ R x ((f x H.length H).getD j []) := by
  constructor
  · intro hwin x H hH hlen hbad
    exact terminal_completion P f r q hwin x H hH hlen hbad
  · intro hterminal x H hH
    classical
    let a := resource r x.length - 1
    have hapos : a + 1 = resource r x.length := by
      dsimp [a]
      have hp := hrpos x.length
      omega
    have haH : a < H.length := by rw [hH.1]; omega
    by_cases hearly : ∃ t, t < a ∧ ∃ j, j < resource q x.length ∧
        P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])
    · obtain ⟨t,ht,j,hj,hgood⟩ := hearly
      exact ⟨t,by omega,j,hj,hgood⟩
    let K := H.take a
    have hKlen : K.length = a := by simp [K,Nat.min_eq_left haH.le]
    have hK : HistoryShape K.length (resource q x.length)
        (P.refutationLength.eval x.length) K := by
      refine ⟨rfl,?_⟩
      intro B hB
      exact hH.2 B (List.mem_of_mem_take hB)
    have hKbad : ∀ t < K.length, ∀ j < resource q x.length,
        ¬ P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j []) := by
      intro t ht j hj hg
      have hta : t < a := by omega
      have htH : t < H.length := hta.trans haH
      have htake : K.take t = H.take t := by
        simp [K,List.take_take,Nat.min_eq_left hta.le]
      have hget : K.getD t [] = H.getD t [] := by
        rw [List.getD_eq_getElem _ _ ht,List.getD_eq_getElem _ _ htH]
        simp [K]
      rw [htake,hget] at hg
      exact hearly ⟨t,hta,j,hj,hg⟩
    obtain ⟨j,hj,hR⟩ := hterminal x K hK (by omega) hKbad
    have hBmem : H.getD a [] ∈ H := by
      rw [List.getD_eq_getElem _ _ haH]
      exact List.getElem_mem _
    obtain ⟨hBlen,hBshape⟩ := hH.2 _ hBmem
    have hjB : j < (H.getD a []).length := by omega
    have hz : ((H.getD a []).getD j []).length = P.refutationLength.eval x.length := by
      apply hBshape
      rw [List.getD_eq_getElem _ _ hjB]
      exact List.getElem_mem _
    have hvalid : R x ((f x a (H.take a)).getD j []) := by
      simpa [hKlen,K] using hR
    exact ⟨a,by omega,j,hj,(P.represents _ _).mp hvalid _ hz⟩

end StudentTeacher976.Adaptivity.SemanticTeacherRun
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (r q : ℕ → ℕ) (hrpos : ∀ n,0<resource r n) :
    StudentWins P r q f ↔
      ∀ (x : Word) (H : List (List Word)),
        HistoryShape H.length (resource q x.length) (P.refutationLength.eval x.length) H →
        H.length+1=resource r x.length →
        (∀ t<H.length,∀ j<resource q x.length,
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) →
        ∃ j,j<resource q x.length ∧ R x ((f x H.length H).getD j []) := SemanticTeacherRun.wins_iff_terminal P f r q hrpos
end
