-- Prove2me | solution 1 for ContiguousCake597.Approximate.eol_total
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:30:06.113776+00:00
-- url     : https://prove2.me/submissions/24f072a9-471b-43ca-a5a2-36034f68baf0

import Definitions.hex_7b.hex_8d.Def_QuasiStrictNE_EndOfLine

open QuasiStrictNE ConstrSOSP

theorem solution (s : List Bool) (hs : QuasiStrictNE.EndOfLine.valid s) :
    ∃ t, QuasiStrictNE.EndOfLine.answer s t := by
  obtain ⟨S, P, hS, hP, hn, h1, hP0, hS0, rfl⟩ := hs
  have lenS : ∀ x, (S.eval x).length = S.n := by
    intro x; simp [Circuit.eval, hS.2.1]
  have lenP : ∀ x, (P.eval x).length = S.n := by
    intro x; simp [Circuit.eval, hP.2.1, hn]
  by_contra hno
  have key : ∀ x : List Bool, x.length = S.n → P.eval (S.eval x) = x := by
    intro x hx
    by_contra hne
    exact hno ⟨x, S, P, hS, hP, hn, h1, hP0, hS0, rfl, hx, Or.inl hne⟩
  let F : List.Vector Bool S.n → List.Vector Bool S.n := fun x => ⟨S.eval x.1, lenS _⟩
  have hinj : Function.Injective F := by
    intro x y hxy
    have h := congrArg (fun v : List.Vector Bool S.n => P.eval v.1) hxy
    simp only [F] at h
    rw [key _ x.2, key _ y.2] at h
    exact Subtype.ext h
  have hsurj : Function.Surjective F := Finite.surjective_of_injective hinj
  obtain ⟨y, hy⟩ := hsurj ⟨List.replicate S.n false, by simp⟩
  have hy' : S.eval y.1 = List.replicate S.n false := congrArg Subtype.val hy
  have : y.1 = List.replicate S.n false := by
    rw [← key _ y.2, hy', hP0]
  exact hS0 (this ▸ hy')
