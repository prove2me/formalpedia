-- Prove2me | Theorems.hex_0d.hex_da.Thm_GlobalTheory_CompanionTheory_HopfPrim_exists_form_of_primitive
-- name    : GlobalTheory.CompanionTheory.HopfPrim.exists_form_of_primitive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:35.789537+00:00
-- url     : https://prove2.me/theorems/0ddab7d4-e4d2-4def-a323-07a9bebc5ff1
-- title:
--   Hopf Prim: exists form of primitive
-- statement:
--   The Hopf Prim construction uses the exists form of primitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean#L82-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveElementPowersIndep.lean#L82-L102

import Mathlib
import Definitions.hex_47.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfPrim
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A]

theorem GlobalTheory.CompanionTheory.HopfPrim.exists_form_of_primitive (f : A)
    (hf : Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) (hf0 : f ≠ 0) :
    ∃ y : A →ₗ[k] k, y 1 = 0 ∧ y f = 1 := by sorry
