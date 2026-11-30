-- Prove2me | Theorems.hex_45.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_TopTA_frame_blockW_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA.frame_blockW_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:33:13.307933+00:00
-- url     : https://prove2.me/theorems/45c5c24e-1a29-5ac0-bde3-fd117206b673
-- title:
--   Top TA: frame block W mem
-- statement:
--   The Top TA construction uses the frame block W mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/FrameBlockWMem.lean#L73-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/FrameBlockWMem.lean#L73-L104

import Definitions.hex_03.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_L2BoundedOnSmooth
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_89.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_SchurB
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_ff.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_FrameBlockWMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.TopTA.frame_blockW_mem {z : Fin (2 * r + k + 1) → ℂ} {g : Mat k r} (hg : Formalism.MainNotions.S.IsFrameW k r z g)
    {h : Matrix (Fin k) (Fin k) ℂ} (hu : h ∈ Matrix.unitaryGroup (Fin k) ℂ) :
    g * Formalism.MainNotions.S.blockW k r h * g⁻¹ ∈ UWset k r z := by sorry
