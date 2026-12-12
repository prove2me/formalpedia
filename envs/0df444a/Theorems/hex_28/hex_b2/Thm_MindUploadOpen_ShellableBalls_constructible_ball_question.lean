-- Prove2me | Theorems.hex_28.hex_b2.Thm_MindUploadOpen_ShellableBalls_constructible_ball_question
-- name    : MindUploadOpen.ShellableBalls.constructible_ball_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:13:35.358383+00:00
-- url     : https://prove2.me/theorems/28b2da58-ff9c-5636-b6bb-827f35a7bb70
-- title:
--   Open: is a constructible simplicial ball convex-union representable?
-- statement:
--   The proposition is that every finite simplicial complex whose geometric realization is homeomorphic to a finite-dimensional closed ball and which is constructible has a convex-union realization in some finite-dimensional real space.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 . Question 10.4, constructible-ball branch, grouped with its shellable-ball branch in the same mission. The affirmative statement is not an established theorem. No fixed representation dimension, collapsibility, or shellability is additionally assumed. See also Jeffs PhD thesis (2021), Question 7.4.4, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf .

import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.ShellableBalls

theorem MindUploadOpen.ShellableBalls.constructible_ball_question
    (n : ℕ) (K : Code n) (hK : IsSimplicial K)
    (hball : IsBall K) (hconstruct : Constructible K) :
    ConvexUnionRepresentable K := by sorry
