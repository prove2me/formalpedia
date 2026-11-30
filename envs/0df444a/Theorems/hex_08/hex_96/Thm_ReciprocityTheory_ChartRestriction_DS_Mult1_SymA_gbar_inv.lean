-- Prove2me | Theorems.hex_08.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_gbar_inv
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.gbar_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:02:49.043938+00:00
-- url     : https://prove2.me/theorems/0896d0de-0d06-5692-8a7a-e0a844de141f
-- title:
--   Sym A: gbar inv
-- statement:
--   The Sym A construction uses the gbar inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BigCellCommuteFrameElement.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BigCellCommuteFrameElement.lean#L69-L70

import Definitions.hex_fa.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MulVecApplyOfRow
import Definitions.hex_de.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BigCellCommuteFrameElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal ComplexConjugate
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) (hE : IsUnit (embWb k r γ).det)
include hE

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.gbar_inv {x : Mat k r} (hx : IsUnit x.det) : gbar k r γ x⁻¹ = (gbar k r γ x)⁻¹ := by sorry
