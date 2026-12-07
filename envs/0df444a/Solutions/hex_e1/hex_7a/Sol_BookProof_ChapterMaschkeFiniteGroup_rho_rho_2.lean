-- Prove2me | solution 2 for BookProof.ChapterMaschkeFiniteGroup.rho_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:37:14.661296+00:00
-- url     : https://prove2.me/submissions/528e7439-6d0e-4b3c-b4f4-d882184b90ba

-- Generated from ChapterMaschkeFiniteGroup.lean — theorem BookProof.ChapterMaschkeFiniteGroup.rho_rho
import Mathlib
import Definitions.hex_cd.hex_1e.Def_ChapterMaschkeFiniteGroup
open BookProof.ChapterMaschkeFiniteGroup



variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
theorem solution (ρ : Representation ℂ G V) (a b : G) (x : V) :
    ρ a (ρ b x) = ρ (a * b) x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
