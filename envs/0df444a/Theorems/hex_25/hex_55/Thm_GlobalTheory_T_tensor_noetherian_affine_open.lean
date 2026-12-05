-- Prove2me | Theorems.hex_25.hex_55.Thm_GlobalTheory_T_tensor_noetherian_affine_open
-- name    : GlobalTheory.T.tensor_noetherian_affine_open
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:16:54.812486+00:00
-- url     : https://prove2.me/theorems/25557b43-955d-5dfe-ba8a-2682884fea61
-- title:
--   T: tensor noetherian affine open
-- statement:
--   The T construction uses the tensor noetherian affine open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorNoetherianAffineOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorNoetherianAffineOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_67.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorNoetherianAffineOpen
import Mathlib
import Definitions.hex_e0.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowIdeal
import Definitions.hex_76.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorNoetherianAffineOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensor_noetherian_affine_open : ∀ {X : Scheme.{0}} (J : X.IdealSheafData) {Z : Scheme.{0}} (ψ : Z ⟶ J.subscheme), IsProper ψ → ∀ (V : X.Opens), IsAffineOpen V → ∀ (U : Z.Opens), IsAffineOpen U → ∀ h : U ≤ (ψ ≫ J.subschemeι) ⁻¹ᵁ V, letI : Algebra Γ(X, V) Γ(Z, U) := ((ψ ≫ J.subschemeι).appLE V U h).hom.toAlgebra; ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra Γ(X, V) R], IsNoetherianRing (R ⊗[Γ(X, V)] Γ(Z, U)) := by sorry
