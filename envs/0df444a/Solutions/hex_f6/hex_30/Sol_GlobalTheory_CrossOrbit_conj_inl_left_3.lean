-- Prove2me | solution 3 for GlobalTheory.CrossOrbit.conj_inl_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:32:30.334662+00:00
-- url     : https://prove2.me/submissions/0d7614ca-b3d9-45e7-8eea-c5b79aef8b17

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ]
theorem solution (φ : Γ →* MulAut G) (x : G ⋊[φ] Γ) (g : G) :
    (x⁻¹ * inl g * x).left = (φ x.right⁻¹ x.left)⁻¹ * φ x.right⁻¹ g * φ x.right⁻¹ x.left := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold inl; try unfold left; try unfold x.right; first | rfl | ring | abel | norm_num | simp_all | grind)
