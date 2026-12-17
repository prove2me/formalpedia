-- Prove2me | Theorems.hex_08.hex_dc.Thm_GlobalTheory_FlagCell2_add_sum_coord_apply
-- name    : GlobalTheory.FlagCell2.add_sum_coord_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:41.25548+00:00
-- url     : https://prove2.me/theorems/08dccfef-c63b-5fe5-b33c-703441854420
-- title:
--   Flag Cell2: add sum coord apply
-- statement:
--   The Flag Cell2 construction uses the add sum coord apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLinePotentialHessianDetOwnRow.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLinePotentialHessianDetOwnRow.lean#L38-L41

import Mathlib
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BsLApply
import Definitions.hex_70.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogAffForm
import Definitions.hex_cf.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSchurBilinearEntry
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosDefGrD
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtFlagCellGradedLinePotential
import Definitions.hex_f2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLinePotentialHessianDetOwnRow
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc GlobalTheory.FlagCell2
open GlobalTheory.FlagFibre (Low)
open scoped Matrix ContDiff ComplexOrder ENNReal Classical
open GlobalTheory GlobalTheory.FlagCell2

theorem GlobalTheory.FlagCell2.add_sum_coord_apply {n : ℕ} {B : Type} [Fintype B] (e : B → Fin n) (he : Function.Injective e)
    (z : V n) (t : B → ℂ) (k : Fin n) :
    (z + ∑ a, t a • coordVec (e a)) k = z k + ∑ a, if k = e a then t a else 0 := by sorry
