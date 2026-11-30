-- Prove2me | Theorems.hex_45.hex_3e.Thm_GlobalTheory_T_padic_isometry_equivariance
-- name    : GlobalTheory.T.padic_isometry_equivariance
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:15.167575+00:00
-- url     : https://prove2.me/theorems/453ed307-76d9-5a5f-aa8a-3c807d43c043
-- title:
--   T: padic isometry equivariance
-- statement:
--   The T construction uses the padic isometry equivariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicIsometryEquivarianceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicIsometryEquivarianceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_91.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIsometryEquivariance
import Definitions.hex_f3.hex_c2.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ProIsoAt
import Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIsometryEquivarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padic_isometry_equivariance : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] (L L' : Type) [AddCommGroup L] [Module O L] [AddCommGroup L'] [Module O L'] (B : LinearMap.BilinForm ℤ L) (B' : LinearMap.BilinForm ℤ L') [Module.Projective O L] [Module.Finite ℤ L] [Module.Free ℤ L] [Module.Finite ℤ L'] [Module.Free ℤ L'] (φ : (ℤ_[p] ⊗[ℤ] L) ≃ₗ[ℤ_[p]] (ℤ_[p] ⊗[ℤ] L')), (∀ (a : O) (x : L), φ (1 ⊗ₜ (a • x)) = LinearMap.baseChange ℤ_[p] (LinearMap.lsmul O L' a).toAddMonoidHom.toIntLinearMap (φ (1 ⊗ₜ x))) → (∀ u v, B'.baseChange ℤ_[p] (φ u) (φ v) = B.baseChange ℤ_[p] u v) → Nonempty (ProIsoAt p O B B') := by sorry
