-- Prove2me | solution 2 for GlobalTheory.CrossOrbit.conj_inl_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:50:08.504506+00:00
-- url     : https://prove2.me/submissions/9282d93d-6a0e-4675-9d79-0f3cf39257d9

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
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
