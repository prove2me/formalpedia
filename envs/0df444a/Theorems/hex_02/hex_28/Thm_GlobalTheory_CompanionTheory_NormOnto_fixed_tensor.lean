-- Prove2me | Theorems.hex_02.hex_28.Thm_GlobalTheory_CompanionTheory_NormOnto_fixed_tensor
-- name    : GlobalTheory.CompanionTheory.NormOnto.fixed_tensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:41.332037+00:00
-- url     : https://prove2.me/theorems/02282c00-83f3-473b-900a-ea872366e4ce
-- title:
--   Norm Onto: fixed tensor
-- statement:
--   The Norm Onto construction uses the fixed tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L309-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormMapFirstProperty.lean#L309-L333

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto

theorem GlobalTheory.CompanionTheory.NormOnto.fixed_tensor {κ κ' A : Type*} [Field κ] [CommRing κ'] [Algebra κ κ'] [CommRing A] [Algebra κ A]
    (τ : κ' ≃ₐ[κ] κ') (hfix : ∀ z : κ', τ z = z → z ∈ Set.range (algebraMap κ κ'))
    (s : κ' ⊗[κ] A) (hs : Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id κ A) s = s) :
    ∃ t : A, s = 1 ⊗ₜ[κ] t := by sorry
