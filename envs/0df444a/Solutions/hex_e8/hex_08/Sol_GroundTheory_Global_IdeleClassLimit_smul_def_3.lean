-- Prove2me | solution 3 for GroundTheory.Global.IdeleClassLimit.smul_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:54:23.451388+00:00
-- url     : https://prove2.me/submissions/2f73af8f-ffc7-4fc7-a741-90a86cab31b0

import Mathlib
import Definitions.hex_a9.hex_3c.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassMapIdeleClassMap
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_39.hex_77.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsOpenSubgroupMemFixedModule
import Definitions.hex_b7.hex_5b.Def_GroundTheory_GlobalFields_IdeleClassGroup_IdeleClassEquivIdeleClassMapOfComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField AdeleBaseChange
open scoped NumberField.AdeleRing
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
theorem solution (σ : ℚ̄ ≃ₐ[ℚ] ℚ̄) (z : IdeleClassLimit) : σ • z = galoisHom σ z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold galoisHom; first | rfl | simp_all | ring | omega | grind | aesop)
