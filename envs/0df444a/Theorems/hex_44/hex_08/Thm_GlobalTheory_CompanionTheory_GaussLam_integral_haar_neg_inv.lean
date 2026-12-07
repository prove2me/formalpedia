-- Prove2me | Theorems.hex_44.hex_08.Thm_GlobalTheory_CompanionTheory_GaussLam_integral_haar_neg_inv
-- name    : GlobalTheory.CompanionTheory.GaussLam.integral_haar_neg_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:49.53946+00:00
-- url     : https://prove2.me/theorems/440843aa-3f37-57b1-9f73-65cf64dcafbe
-- title:
--   Gauss Lam: integral haar neg inv
-- statement:
--   The Gauss Lam construction uses the integral haar neg inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilConstantQuadraticCharacter.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilConstantQuadraticCharacter.lean#L26-L52

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_81.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilConstantQuadraticCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GaussLam.integral_haar_neg_inv (f : F → ℂ) :
    ∫ x, f x ∂haarIntegers F =
      ∫ a, ((modulus a : ℝ))⁻¹ • ((modulus a : ℝ))⁻¹ • f (-a⁻¹) ∂haarIntegers F := by sorry
