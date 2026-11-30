-- Prove2me | Theorems.hex_30.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_base_point_psi_exp_formula
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.base_point_psi_exp_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:32:17.650534+00:00
-- url     : https://prove2.me/theorems/30f5d9fc-4c0b-50b5-9109-142d1a41eba9
-- title:
--   Base: base point psi exp formula
-- statement:
--   The Base construction uses the base point psi exp formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean#L265-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/BasePointPsiExpFormula.lean#L265-L281

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Definitions.hex_d3.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExistsCyclic
import Definitions.hex_fb.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_BasePointPsiExpFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants Finset
open scoped Matrix.Norms.Operator
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.base_point_psi_exp_formula (hk : 1 ≤ k) : ∃ P : Mat k r, Formalism.MainNotions.S.IsCayley k r (parEps k r) P ∧ WCols k r P ∧
    (∀ Y ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r),
      trace (dMat (dNode k r) * (P * Y * P⁻¹)) =
        ∑ a, (Formalism.MainNotions.S.ellA k r (z0 k r) Y a - starRingEnd ℂ (Formalism.MainNotions.S.ellA k r (z0 k r) Y a))) ∧
    ∀ Y ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r), ∀ t : ℝ,
      Formalism.MainNotions.S.psiGen k r (z0 k r) (cBase r t) (NormedSpace.exp Y) =
        Complex.exp ((t : ℂ) * trace (dMat (dNode k r) * (P * Y * P⁻¹))) := by sorry
