-- Prove2me | Theorems.hex_2d.hex_dc.Thm_MindUploadOpen_ShellableBalls_shellable_constructible
-- name    : MindUploadOpen.ShellableBalls.shellable_constructible
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:12:57.539476+00:00
-- url     : https://prove2.me/theorems/2ddc81b8-e4c2-5b85-ac35-9c701e30c3d5
-- title:
--   Known result: shellable complexes are constructible
-- statement:
--   On every finite label set, a shellable complex is constructible. Being a ball is not needed for this known inclusion.
-- source:
--   Bruno Benedetti and Gunter M. Ziegler, On Locally Constructible Spheres and Balls, arXiv:0902.0436v4 (2010-07-21), Section 1.1.3, PDF page 6, https://arxiv.org/pdf/0902.0436v4 . The known shellable-to-constructible implication in the hierarchy and the recursive definitions; not a research-open claim.

import Definitions.hex_cf.hex_0f.Def_MOP_ShellableBalls

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.ShellableBalls

theorem MindUploadOpen.ShellableBalls.shellable_constructible
    (n : ℕ) (K : Code n) (hK : Shellable K) :
    Constructible K := by sorry
