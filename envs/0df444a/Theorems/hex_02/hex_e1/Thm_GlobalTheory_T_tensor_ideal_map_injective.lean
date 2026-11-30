-- Prove2me | Theorems.hex_02.hex_e1.Thm_GlobalTheory_T_tensor_ideal_map_injective
-- name    : GlobalTheory.T.tensor_ideal_map_injective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:08.843604+00:00
-- url     : https://prove2.me/theorems/02e14491-8e33-421e-8be6-e7c9d74a8ea2
-- title:
--   T: tensor ideal map injective
-- statement:
--   The T construction uses the tensor ideal map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorIdealMapInjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorIdealMapInjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_fa.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorIdealMapInjective
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_90.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorIdealMapInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensor_ideal_map_injective : ∀ (O O' R : Type) [CommRing O] [CommRing O'] [Nontrivial O'] [Algebra O O'] [Module.Free O O'] [CommRing R] [Algebra O R] (I : Ideal R) (x : R), (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) x ∈ Ideal.map (Algebra.TensorProduct.includeRight : R →ₐ[O] O' ⊗[O] R) I → x ∈ I := by sorry
