-- Prove2me | Theorems.hex_3b.hex_eb.Thm_ReciprocityTheory_AnForm_R_WData_continuousOn_fib
-- name    : ReciprocityTheory.AnForm.R.WData.continuousOn_fib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:47:11.578732+00:00
-- url     : https://prove2.me/theorems/3beb5e7a-e885-4b96-8d6e-ae05106bdeab
-- title:
--   WData: continuous On fib
-- statement:
--   The WData construction uses the continuous On fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ContinuousOnOfCharts.lean#L204-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ContinuousOnOfCharts.lean#L204-L217

import Definitions.hex_ab.hex_96.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemBasicOpenSecHomIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_bf.hex_39.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ContinuousOnOfCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
open ReciprocityTheory.AnForm.R.WData
attribute [local instance] WData.lft
variable (w : WData P D hP)

theorem ReciprocityTheory.AnForm.R.WData.continuousOn_fib (p : (k : K) → ι k) (l : Fin (w.m p)) :
    ContinuousOn (w.fib p l) (w.overP p) := by sorry
