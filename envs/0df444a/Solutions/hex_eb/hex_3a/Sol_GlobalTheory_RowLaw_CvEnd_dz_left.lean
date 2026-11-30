-- Prove2me | solution 1 for GlobalTheory.RowLaw.CvEnd.dz_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:51:09.38686+00:00
-- url     : https://prove2.me/submissions/cb043012-9b8d-426f-a416-5d87fd8faf0f

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_b0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AdjointEndPairMemGaugedCurveLogarithms
import Theorems.hex_a9.hex_02.Thm_GlobalTheory_RowLaw_CvEnd_dz_of_two
import Theorems.hex_28.hex_5c.Thm_GlobalTheory_RowLaw_CvEnd_dz_X_mul
import Theorems.hex_37.hex_63.Thm_GlobalTheory_RowLaw_CvEnd_matrixEnd_const
import Theorems.hex_04.hex_56.Thm_GlobalTheory_RowLaw_CvEnd_subst_endP
import Theorems.hex_55.hex_ec.Thm_GlobalTheory_RowLaw_CvEnd_hAt_two
import Theorems.hex_0a.hex_d3.Thm_GlobalTheory_RowLaw_CvEnd_gp_const
import Theorems.hex_cb.hex_ed.Thm_GlobalTheory_RowLaw_CvEnd_gp_ord
import Theorems.hex_35.hex_04.Thm_GlobalTheory_RowLaw_CvEnd_subst_gp
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
noncomputable section
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.CvEnd
open MvPowerSeries
variable {C : Type} [Field C]
variable {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {X : RawChart C d I κ}
namespace GlobalTheory.RowLaw.CvEnd
theorem _root_.solution (H : RLaw X V) (M : Matrix κ κ C) (i : κ) :
    dz i (hAt X (endP X M (gp C κ (0 : Fin 2))) (gp C κ 1)) =
      subst (endP X M (MvPowerSeries.X : κ → MvPowerSeries κ C)) (dz i X.h) := by
  classical
  have hX : ∀ i : κ, constantCoeff (MvPowerSeries.X i : MvPowerSeries κ C) = 0 := fun i => constantCoeff_X i
  have h := dz_of_two i (hAt_two H (matrixEnd_const H M (gp_const (0 : Fin 2))) (gp_const 1) gp_ord)
  rw [map_sub, sub_eq_zero, map_sum] at h
  have e : ∀ f : MvPowerSeries κ C, subst (endP X M (gp C κ (0 : Fin 2))) f =
      rename (e0 κ) (subst (endP X M (MvPowerSeries.X : κ → MvPowerSeries κ C)) f) := by
    intro f
    rw [← subst_gp, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (matrixEnd_const H M hX))
      (hasSubst_of_constantCoeff_zero (gp_const _))]
    congr 1
    funext x
    rw [subst_endP H M (gp_const _)]
  rw [h]
  simp only [e]
  unfold gp
  simp [dz_X_mul]
end GlobalTheory.RowLaw.CvEnd
