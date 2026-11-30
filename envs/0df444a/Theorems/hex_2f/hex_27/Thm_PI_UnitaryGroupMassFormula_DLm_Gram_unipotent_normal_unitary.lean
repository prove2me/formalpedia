-- Prove2me | Theorems.hex_2f.hex_27.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_unipotent_normal_unitary
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.unipotent_normal_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:38:38.055544+00:00
-- url     : https://prove2.me/theorems/2f273179-5eaa-5699-a31e-86e37d5b2007
-- title:
--   Gram: unipotent normal unitary
-- statement:
--   The Gram construction uses the unipotent normal unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/UnipotentHaarConjInvariant.lean#L16-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/UnipotentHaarConjInvariant.lean#L16-L31

import Definitions.hex_d4.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFgFib
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_29.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_UnipotentHaarConjInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram

theorem PI.UnitaryGroupMassFormula.DLm.Gram.unipotent_normal_unitary {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : C2.StdZ k r z) {a u : B.Mat k r}
    (ha : a ∈ UWset k r z) (hu : u ∈ C2.N0set k r z) : a * u * a⁻¹ ∈ C2.N0set k r z := by sorry
