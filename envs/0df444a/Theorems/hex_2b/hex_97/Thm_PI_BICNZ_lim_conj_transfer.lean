-- Prove2me | Theorems.hex_2b.hex_97.Thm_PI_BICNZ_lim_conj_transfer
-- name    : PI.BICNZ.lim_conj_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:25:48.558058+00:00
-- url     : https://prove2.me/theorems/2b97dbf6-4d39-5790-b009-c635bd5b758e
-- title:
--   BICNZ: lim conj transfer
-- statement:
--   The BICNZ construction uses the lim conj transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/MeasurableTripleProduct.lean#L186-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/MeasurableTripleProduct.lean#L186-L209

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}

theorem PI.BICNZ.lim_conj_transfer (μW μN : Measure (Mt k r)) [SigmaFinite μW] [SigmaFinite μN] (U : Set (Mat k r))
    (hW : ∀ᵐ h ∂μW, Matrix.of h ∈ U) (hC : ∀ h : Mt k r, Matrix.of h ∈ U → μN.map (conjM (Matrix.of h)⁻¹) = μN)
    (f g : Mt k r × Mt k r → ℂ) (hf : Integrable f (μW.prod μN))
    (hfg : ∀ᵐ x ∂(μW.prod μN), f (x.1, conjM (Matrix.of x.1)⁻¹ x.2) = g x) :
    Integrable g (μW.prod μN) ∧ ∫ x, g x ∂(μW.prod μN) = ∫ x, f x ∂(μW.prod μN) := by sorry
