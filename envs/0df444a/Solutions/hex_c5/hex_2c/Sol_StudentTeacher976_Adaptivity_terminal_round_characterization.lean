-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.terminal_round_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:39:36.038128+00:00
-- url     : https://prove2.me/submissions/b4e19829-98fa-45f8-8bc4-a8888837775b

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game

set_option autoImplicit false

section

set_option autoImplicit false

namespace StudentTeacher976.Adaptivity.SemanticTeacherRun
open QAdvFew.PoQOracle

noncomputable def reply {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (x y : Word) : Word := by
  classical
  exact if h : ∃ z : Word, z.length = P.refutationLength.eval x.length ∧
      ¬ P.test x y z then h.choose
    else List.replicate (P.refutationLength.eval x.length) false

theorem reply_length {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (x y : Word) :
    (reply P x y).length = P.refutationLength.eval x.length := by
  classical
  unfold reply
  split
  · rename_i h
    exact h.choose_spec.1
  · simp

theorem reply_sound {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (x y : Word)
    (h : P.test x y (reply P x y)) : R x y := by
  classical
  by_contra hbad
  have hex : ∃ z : Word, z.length = P.refutationLength.eval x.length ∧
      ¬ P.test x y z := by
    have hn := mt (P.represents x y).mpr hbad
    push_neg at hn
    exact hn
  have hr : reply P x y = hex.choose := by simp only [reply, dif_pos hex]
  rw [hr] at h
  exact hex.choose_spec.2 h

noncomputable def batch {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (q : ℕ → ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j =>
    reply P x ((f x t H).getD j [])

theorem batch_shape {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (q : ℕ → ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch P f q x t H).length = resource q x.length ∧
      ∀ z ∈ batch P f q x t H, z.length = P.refutationLength.eval x.length := by
  refine ⟨by simp [batch], ?_⟩
  intro z hz
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
  exact reply_length P x _

theorem terminal_completion {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (r q : ℕ → ℕ)
    (hwin : StudentWins P r q f) (x : Word) (H : List (List Word))
    (hH : HistoryShape H.length (resource q x.length)
      (P.refutationLength.eval x.length) H)
    (hlen : H.length + 1 = resource r x.length)
    (hbad : ∀ t < H.length, ∀ j < resource q x.length,
      ¬ P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) :
    ∃ j, j < resource q x.length ∧ R x ((f x H.length H).getD j []) := by
  let B := batch P f q x H.length H
  have hshape : HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) (H ++ [B]) := by
    refine ⟨by simpa using hlen, ?_⟩
    intro C hC
    rcases List.mem_append.mp hC with hC | hC
    · exact hH.2 C hC
    · have : C = B := by simpa using hC
      subst C
      exact batch_shape P f q x H.length H
  obtain ⟨t, ht, j, hj, hgood⟩ := hwin x (H ++ [B]) hshape
  have htlast : t = H.length := by
    by_contra hn
    have hlt : t < H.length := by omega
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
      List.getD_append H [B] [] t hlt] at hgood
    exact hbad t hlt j hj hgood
  subst t
  have htake : (H ++ [B]).take H.length = H := by simp
  have hget : (H ++ [B]).getD H.length [] = B := by
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  rw [htake, hget] at hgood
  have hreply : B.getD j [] = reply P x ((f x H.length H).getD j []) := by
    dsimp only [B, batch]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    simp
  rw [hreply] at hgood
  exact ⟨j, hj, reply_sound P x _ hgood⟩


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
