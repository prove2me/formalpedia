-- Prove2me | Theorems.hex_2b.hex_40.Thm_P2M_ReciprocityTheory_AnForm_R_WData_surj__da80eabe54b1
-- name    : P2M_ReciprocityTheory_AnForm_R_WData_surj__da80eabe54b1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:39:27.97015+00:00
-- url     : https://prove2.me/theorems/2b40da45-e35a-50e7-b7ae-9395248dafdd
-- title:
--   P2 M Reciprocity Theory An Form R WData surj  da80eabe54b1: P2 M Reciprocity Theory An Form R WData surj  da80eabe54b1
-- statement:
--   The P2 M Reciprocity Theory An Form R WData surj  da80eabe54b1 construction uses the P2 M Reciprocity Theory An Form R WData surj  da80eabe54b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/Surj.lean#L17-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/Surj.lean#L17-L42

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_b4.hex_5c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_Surj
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
variable (w : WData P D hP)

theorem P2M_ReciprocityTheory_AnForm_R_WData_surj__da80eabe54b1 (hD : IsMultiHomogIdeal D) (z : (Σ k, ι k) → ℂ) (hz : z ∈ conePts P)
    (hzD : z ∉ conePts D) :
    ∃ c, ∃ x ∈ w.src c, SameOrbit (fun q => eval (w.coord c x) (w.lift c q)) z := by sorry

alias «ReciprocityTheory».«AnForm».«R».«WData».«surj'» := P2M_ReciprocityTheory_AnForm_R_WData_surj__da80eabe54b1
