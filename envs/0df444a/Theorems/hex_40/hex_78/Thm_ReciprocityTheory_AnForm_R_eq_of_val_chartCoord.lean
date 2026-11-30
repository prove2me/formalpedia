-- Prove2me | Theorems.hex_40.hex_78.Thm_ReciprocityTheory_AnForm_R_eq_of_val_chartCoord
-- name    : ReciprocityTheory.AnForm.R.eq_of_val_chartCoord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:08.393144+00:00
-- url     : https://prove2.me/theorems/4078a6db-c390-556b-99e9-4accf65e89ae
-- title:
--   R: eq of val chart Coord
-- statement:
--   The R construction uses the eq of val chart Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L91-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/ExistsClosedOfChartIdeal.lean#L91-L110

import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_e5.hex_6c.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsBasicOpenCover
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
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

theorem ReciprocityTheory.AnForm.R.eq_of_val_chartCoord (p : (k : K) → ι k) (y y' : projX P hP) (hy : y ∈ (chartOpen hP p).1)
    (hy' : y' ∈ (chartOpen hP p).1) (hc : IsClosed ({y} : Set (projX P hP)))
    (hc' : IsClosed ({y'} : Set (projX P hP)))
    (h : ∀ q, val (toSpecC hP) (chartCoord hP p q) y hy = val (toSpecC hP) (chartCoord hP p q) y' hy') :
    y = y' := by sorry
