-- Prove2me | Theorems.hex_34.hex_59.Thm_Formalism_L2_SG_BesselSplit_beOp_add_left
-- name    : Formalism.L2.SG.BesselSplit.beOp_add_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:30:54.323214+00:00
-- url     : https://prove2.me/theorems/3459cbac-cfc6-57e8-8dee-a89fabe843ce
-- title:
--   Bessel Split: be Op add left
-- statement:
--   The Bessel Split construction uses the be Op add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/BesselSplit.lean#L110-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/BesselSplit.lean#L110-L115

import Mathlib
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_b4.hex_d9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SmoothTranslationMeasure_SmoothTranslate
import Definitions.hex_52.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_BesselSplit
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.BesselSplit
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature MeasureTheory Finset
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]

theorem Formalism.L2.SG.BesselSplit.beOp_add_left (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (σ : Mat k r → (H →L[ℂ] H))
    (π : Mat k r → (Vp →L[ℂ] Vp)) (ψ : Mat k r → ℂ) {v₁ v₂ v' : H}
    (h₁ : Integrable (beInt σ π ψ v₁ v') (μW.prod μN)) (h₂ : Integrable (beInt σ π ψ v₂ v') (μW.prod μN)) :
    beOp μW μN σ π ψ (v₁ + v₂) v' = beOp μW μN σ π ψ v₁ v' + beOp μW μN σ π ψ v₂ v' := by sorry
