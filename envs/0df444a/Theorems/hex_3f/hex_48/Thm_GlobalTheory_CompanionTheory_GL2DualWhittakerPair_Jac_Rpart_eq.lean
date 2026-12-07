-- Prove2me | Theorems.hex_3f.hex_48.Thm_GlobalTheory_CompanionTheory_GL2DualWhittakerPair_Jac_Rpart_eq
-- name    : GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.Rpart_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:41.260486+00:00
-- url     : https://prove2.me/theorems/3f48c416-a566-5010-85a2-3798db8526b4
-- title:
--   Jac: Rpart eq
-- statement:
--   The Jac construction uses the Rpart eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L119-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierWeylTransposeInverse.lean#L119-L134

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

theorem GlobalTheory.CompanionTheory.GL2DualWhittakerPair.Jac.Rpart_eq (ψ : AddChar F Circle) (Φ : Matrix (Fin 2) (Fin 3) F → ℂ) (h z : GL (Fin 2) F) :
    Rpart ψ (Pf Φ h z) =
      ∫ X, gI ψ Φ (-(z.valᵀ * w2.val * h.val)) ((z⁻¹ : GL (Fin 2) F).val *ᵥ e1)
          (kr (z⁻¹ : GL (Fin 2) F).val (tinv h).val *ᵥ X)
        ∂GroundTheory.Heights₂.Theta.selfDualPi (Fin 2 × Fin 2) ψ := by sorry
