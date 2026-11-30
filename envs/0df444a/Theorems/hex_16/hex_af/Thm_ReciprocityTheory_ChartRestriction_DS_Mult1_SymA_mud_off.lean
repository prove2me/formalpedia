-- Prove2me | Theorems.hex_16.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SymA_mud_off
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.mud_off
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:54:17.39137+00:00
-- url     : https://prove2.me/theorems/16af315e-fbfa-524a-8f22-ee5356e62152
-- title:
--   Sym A: mud off
-- statement:
--   The Sym A construction uses the mud off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BigCellCommuteFrameElement.lean#L102-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/BigCellCommuteFrameElement.lean#L102-L105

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.mud_off (d : ℂ) (x y : Fin (k + 1)) (h : (x ≠ 0 ∧ x ≠ Fin.last k) ∨ (y ≠ 0 ∧ y ≠ Fin.last k)) :
    mud k d x y = if x = y then 1 else 0 := by sorry
