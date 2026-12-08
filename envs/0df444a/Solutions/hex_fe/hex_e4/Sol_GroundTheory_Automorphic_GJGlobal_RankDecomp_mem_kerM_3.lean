-- Prove2me | solution 3 for GroundTheory.Automorphic.GJGlobal.RankDecomp.mem_kerM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:16.292714+00:00
-- url     : https://prove2.me/submissions/74e20f76-f684-4fc0-9920-5215cf132ee0

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}
theorem solution {Z : Matrix (Fin n) (Fin n) K} {v : Fin n → K} : v ∈ kerM Z ↔ Z.mulVec v = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold kerM; try unfold Z.mulVec; first | tauto | simp_all | grind | aesop)
