-- Prove2me | Theorems.hex_08.hex_f6.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_dFT_eq
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.dFT_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:02.559828+00:00
-- url     : https://prove2.me/theorems/08f669bd-f0c2-5f49-8d76-06eddcd8de5a
-- title:
--   Jac: d FT eq
-- statement:
--   The Jac construction uses the d FT eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L109-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L109-L117

import Mathlib
import Definitions.hex_56.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lpart
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_f2.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierWeylTransposeInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.GL2DualWhittakerPair
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2DualWhittakerPair GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac
open scoped NNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.dFT_eq (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F) :
    dFT ψ Φ (tinv (dg2 (-1) (-1) * z)⁻¹ * w2 * h).val
        (((dg2 (-1) (-1) * z)⁻¹ : GL (Fin 2) F).val *ᵥ e1) =
      ∫ N, gI ψ Φ (-(z.valᵀ * w2.val * h.val)) ((z⁻¹ : GL (Fin 2) F).val *ᵥ e1) N
        ∂GroundTheory.Heights₂.Theta.selfDualPi (Fin 2 × Fin 2) ψ := by sorry
