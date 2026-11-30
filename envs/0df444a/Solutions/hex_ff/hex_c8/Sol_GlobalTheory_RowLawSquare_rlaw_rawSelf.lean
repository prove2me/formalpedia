-- Prove2me | solution 1 for GlobalTheory.RowLawSquare.rlaw_rawSelf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:07.621648+00:00
-- url     : https://prove2.me/submissions/7f45d44d-45b2-408c-a0ed-d89b7f6f9faa

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_RowLawSquare_intS_X
import Theorems.hex_49.hex_57.Thm_GlobalTheory_RowLawSquare_coeff_rename_low
import Theorems.hex_43.hex_c3.Thm_GlobalTheory_RowLawSquare_cc_sb
import Theorems.hex_0c.hex_4d.Thm_GlobalTheory_RowLawSquare_zc1
import Theorems.hex_65.hex_62.Thm_GlobalTheory_RowLawSquare_zc2
import Theorems.hex_b5.hex_07.Thm_GlobalTheory_RowLawSquare_zc3
import Theorems.hex_56.hex_f0.Thm_GlobalTheory_RowLawSquare_intS_sb
import Theorems.hex_76.hex_11.Thm_GlobalTheory_RowLawSquare_zc_lg
import Theorems.hex_64.hex_df.Thm_GlobalTheory_RowLawSquare_h_axes
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_RowLawSquare_zc_law
import Theorems.hex_54.hex_fa.Thm_GlobalTheory_RowLawSquare_ex_lg
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_RowLawSquare_lg_ex
import Theorems.hex_31.hex_5b.Thm_GlobalTheory_RowLawSquare_exp_gauge_cocycle_first_variable
import Theorems.hex_57.hex_78.Thm_GlobalTheory_RowLawSquare_exp_gauge_cocycle_second_variable
import Theorems.hex_85.hex_2e.Thm_GlobalTheory_RowLawSquare_exp_sy
import Theorems.hex_b6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_col
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_RowLawSquare_subst_lg
import Theorems.hex_6d.hex_9a.Thm_GlobalTheory_RowLawSquare_subst_ex
import Theorems.hex_57.hex_28.Thm_GlobalTheory_RowLawSquare_formalAdd_eq
import Theorems.hex_67.hex_8a.Thm_GlobalTheory_RowLawSquare_zc_addP
import Theorems.hex_5e.hex_2d.Thm_GlobalTheory_RowLawSquare_col_addP
import Theorems.hex_ab.hex_32.Thm_GlobalTheory_RowLawSquare_hAt_eq
import Theorems.hex_5e.hex_32.Thm_GlobalTheory_RowLawSquare_zc_gp
import Theorems.hex_ac.hex_ed.Thm_GlobalTheory_RowLawSquare_h_eq
import Theorems.hex_49.hex_a7.Thm_GlobalTheory_RowLawSquare_intS_exp_add
import Theorems.hex_cb.hex_61.Thm_GlobalTheory_RowLawSquare_cc_hsb
import Theorems.hex_08.hex_65.Thm_GlobalTheory_RowLawSquare_gm_int
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.RowLawSquare
namespace GlobalTheory.RowLawSquare
theorem _root_.solution (C : Type) [Field C] [CharZero C] (V : VF C) (O : Type) [CommRing O] [StarRing O] (dd : ℕ)
    (Y : FBChart C V O dd) (d : ℕ) [NeZero d] (I0 : Type) [Fintype I0] (p : SelfData Y d I0) :
    RLaw (Y.rawSelf p) V where
  charZero := inferInstance
  closed := Y.algClosed
  odd := Y.l_odd
  lin := by
    intro x μ hμ
    have hX : Zc (X : Fin 2 × Fin dd → MvPowerSeries (Fin 2 × Fin dd) C) := fun _ => constantCoeff_X _
    have e := subst_lg Y p hX x
    rw [subst_self, id] at e
    have e2 : (fun q : Fin 1 × Fin dd => (![colOf (X : Fin 2 × Fin dd → MvPowerSeries (Fin 2 × Fin dd) C) x.1] :
        Fin 1 → Fin dd → MvPowerSeries (Fin 2 × Fin dd) C) q.1 q.2) = fun q => X (x.1, q.2) := by
      funext ⟨j, i⟩
      fin_cases j
      rfl
    rw [e, sb, e2, coeff_rename_low (fun q : Fin 1 × Fin dd => (x.1, q.2)) (Y.lg_lin x.2) μ hμ,
      subst_X (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _)]
  exc := by
    intro x
    have hX : Zc (X : Fin 2 × Fin dd → MvPowerSeries (Fin 2 × Fin dd) C) := fun _ => constantCoeff_X _
    have e := subst_ex Y p hX x
    rw [subst_self, id] at e
    rw [e]
    exact cc_sb (zc1 (zc_col hX _)) (Y.ex_const _)
  lgex := by
    intro x
    have hX : Zc (X : Fin 2 × Fin dd → MvPowerSeries (Fin 2 × Fin dd) C) := fun _ => constantCoeff_X _
    have e : (Y.rawSelf p).ex = fun y => sb ![colOf X y.1] (Y.ex y.2) := by
      funext y
      rw [← subst_ex Y p hX y, subst_self, id]
    rw [e, subst_lg Y p fun y => cc_sb (zc1 (zc_col hX _)) (Y.ex_const _)]
    exact lg_ex Y (zc_col hX x.1) x.2
  exlg := by
    intro x
    have hX : Zc (X : Fin 2 × Fin dd → MvPowerSeries (Fin 2 × Fin dd) C) := fun _ => constantCoeff_X _
    have e : (Y.rawSelf p).lg = fun y => sb ![colOf X y.1] (Y.lg y.2) := by
      funext y
      rw [← subst_lg Y p hX y, subst_self, id]
    rw [e, subst_ex Y p fun y => cc_sb (zc1 (zc_col hX _)) (zc_lg Y _)]
    exact ex_lg Y (zc_col hX x.1) x.2
  axes := by
    classical
    intro g e he
    show coeff e (∑ col, hCol col Y.h) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun col _ => ?_
    refine Van.subst (T := {s : Fin 2 × (Fin 2 × Fin dd) | s.1 = g}) {s : Fin 2 × Fin dd | s.1 = g}
      (fun _ => constantCoeff_X _) ?_ (h_axes Y g) e he
    intro s hs ν hν
    rw [coeff_X, if_neg]
    rintro rfl
    exact hν (s.1, (col, s.2)) (by simp) hs
  addInt := by
    intro x
    rw [formalAdd_eq Y p (zc_gp _) (zc_gp _)]
    refine intS_sb V (zc2 (zc_col (zc_gp _) _) (zc_col (zc_gp _) _)) ?_ (Y.intF _)
    intro j i
    fin_cases j <;> exact intS_X V _
  ph1 := by
    have z := fun (j : Fin 3) (col : Fin 2) => zc_col (zc_gp (C := C) (κ := Fin 2 × Fin dd) j) col
    rw [hAt_eq Y p (zc_gp _) (zc_gp _), hAt_eq Y p (zc_gp _) (zc_gp _),
      hAt_eq Y p (zc_addP Y p (zc_gp _) (zc_gp _)) (zc_gp _), col_addP Y p (zc_gp _) (zc_gp _),
      col_addP Y p (zc_gp _) (zc_gp _), add_add_add_comm, add_sub_add_comm]
    refine intS_exp_add ?_ ?_ ?_ ?_
    iterate 2
      rw [map_sub, map_add, cc_hsb Y (z _ _) (z _ _), cc_hsb Y (z _ _) (z _ _),
        cc_hsb Y (zc_law Y (z _ _) (z _ _)) (z _ _), add_zero, sub_zero]
    all_goals
      rw [exp_gauge_cocycle_first_variable Y (z _ _) (z _ _) (z _ _)]
      refine intS_sb V (zc3 (z _ _) (z _ _) (z _ _)) ?_ Y.intPh1
      intro j i
      fin_cases j <;> exact intS_X V _
  ph2 := by
    have z := fun (j : Fin 3) (col : Fin 2) => zc_col (zc_gp (C := C) (κ := Fin 2 × Fin dd) j) col
    rw [hAt_eq Y p (zc_gp _) (zc_gp _), hAt_eq Y p (zc_gp _) (zc_gp _),
      hAt_eq Y p (zc_gp _) (zc_addP Y p (zc_gp _) (zc_gp _)), col_addP Y p (zc_gp _) (zc_gp _),
      col_addP Y p (zc_gp _) (zc_gp _), add_add_add_comm, add_sub_add_comm]
    refine intS_exp_add ?_ ?_ ?_ ?_
    iterate 2
      rw [map_sub, map_add, cc_hsb Y (z _ _) (z _ _), cc_hsb Y (z _ _) (z _ _),
        cc_hsb Y (z _ _) (zc_law Y (z _ _) (z _ _)), add_zero, sub_zero]
    all_goals
      rw [exp_gauge_cocycle_second_variable Y (z _ _) (z _ _) (z _ _)]
      refine intS_sb V (zc3 (z _ _) (z _ _) (z _ _)) ?_ Y.intPh2
      intro j i
      fin_cases j <;> exact intS_X V _
  sy := by
    have z := fun (j : Fin 2) (col : Fin 2) => zc_col (zc_gp (C := C) (κ := Fin 2 × Fin dd) j) col
    rw [h_eq Y p, hAt_eq Y p (zc_gp _) (zc_gp _), hAt_eq Y p (zc_gp _) (zc_gp _), add_sub_add_comm]
    refine intS_exp_add ?_ ?_ ?_ ?_
    iterate 2
      rw [map_sub, cc_hsb Y (z _ _) (z _ _), cc_hsb Y (z _ _) (z _ _), sub_zero]
    all_goals
      rw [exp_sy Y (z _ _) (z _ _)]
      refine intS_sb V (zc2 (z _ _) (z _ _)) ?_ Y.intSy
      intro j i
      fin_cases j <;> exact intS_X V _
  kunit := Y.k_unit
  uint := fun g c x => (gm_int Y p _ _ _).mul_int (p.e_int c x.2)
  sat := by
    intro g
    obtain ⟨w, hw, hew⟩ := p.e_sat
    refine ⟨fun x c => p.gm (p.ty0 c + p.hd) x.1 (1 - g) * w x.2 c,
      fun x c => (gm_int Y p _ _ _).mul_int (hw _ _), fun c c' => ?_⟩
    have key : ∑ x : Fin 2 × Fin dd, (Y.rawSelf p).u g c x * (p.gm (p.ty0 c' + p.hd) x.1 (1 - g) * w x.2 c') =
        (∑ r, p.gm (p.ty0 c' + p.hd) r (1 - g) * p.gm (p.ty0 c) r g) * ∑ x, p.e c x * w x c' := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
      show p.gm (p.ty0 c) r g * p.e c x * _ = _
      ring
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      have hg : 1 - g ≠ g := by fin_cases g <;> decide
      rw [key, hew, p.gm_hyp, if_neg hg, if_pos rfl, one_mul]
    · rw [key, hew, if_neg h, mul_zero]
end GlobalTheory.RowLawSquare
