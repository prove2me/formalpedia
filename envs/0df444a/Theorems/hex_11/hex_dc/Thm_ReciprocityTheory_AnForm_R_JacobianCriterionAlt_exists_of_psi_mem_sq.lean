-- Prove2me | Theorems.hex_11.hex_dc.Thm_ReciprocityTheory_AnForm_R_JacobianCriterionAlt_exists_of_psi_mem_sq
-- name    : ReciprocityTheory.AnForm.R.JacobianCriterionAlt.exists_of_psi_mem_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T09:32:25.180839+00:00
-- url     : https://prove2.me/theorems/11dca8c5-c449-541b-a678-1aa3f079c630
-- title:
--   Jacobian Criterion Alt: exists of psi mem sq
-- statement:
--   The Jacobian Criterion Alt construction uses the exists of psi mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/JacChartA.lean#L184-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/JacChartA.lean#L184-L190

import Mathlib
import Definitions.hex_0f.hex_e8.Def_Lemmata_GeneralBFactLeftMore_Imports
import Definitions.hex_cf.hex_a0.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_JacChartA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R ReciprocityTheory.AnForm.R.JacobianCriterionAlt
open MvPolynomial IsLocalRing
noncomputable section
variable {n : ℕ}
variable {p : Fin n → ℂ} (K : Ideal (MvPolynomial (Fin n) ℂ))

theorem ReciprocityTheory.AnForm.R.JacobianCriterionAlt.exists_of_psi_mem_sq [IsLocalRing (locR K p)] (hK : K ≤ ptI p)
    {l : MvPolynomial (Fin n) ℂ} (hl : psi p K l ∈ maximalIdeal (locR K p) ^ 2) :
    ∃ s, s ∉ ptI p ∧ s * l ∈ ptI p ^ 2 ⊔ K := by sorry
