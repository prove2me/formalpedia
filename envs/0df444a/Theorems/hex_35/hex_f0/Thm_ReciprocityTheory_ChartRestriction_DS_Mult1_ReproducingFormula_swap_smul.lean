-- Prove2me | Theorems.hex_35.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ReproducingFormula_swap_smul
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.swap_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:00:34.426901+00:00
-- url     : https://prove2.me/theorems/35f0f34d-aa6b-5f14-b3c3-593b1107f13e
-- title:
--   Reproducing Formula: swap smul
-- statement:
--   The Reproducing Formula construction uses the swap smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L256-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JReproA.lean#L256-L261

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_72.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JReproA
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.ReproducingFormula.swap_smul {Y P E : Type*} [MeasurableSpace Y] [MeasurableSpace P] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (μ : Measure Y) (ν : Measure P) [SFinite μ] [SFinite ν]
    (f : Y → ℂ) (K : Y → P → E) (hint : Integrable (fun q : Y × P => f q.1 • K q.1 q.2) (μ.prod ν)) :
    ∫ y, f y • ∫ p, K y p ∂ν ∂μ = ∫ p, ∫ y, f y • K y p ∂μ ∂ν := by sorry
