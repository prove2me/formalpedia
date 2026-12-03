-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.derAt_rawU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T04:42:34.630964+00:00
-- url     : https://prove2.me/submissions/80133cf7-cd01-4bb3-a4f5-ab802fd3923f

import Definitions.hex_0b.hex_0b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEq2
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Theorems.hex_66.hex_29.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_rawU_sg
import Theorems.hex_42.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_constantCoeff_rawUnit_exp
import Theorems.hex_50.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_pderiv_expG_U
import Theorems.hex_47.hex_87.Thm_Formalism_G_LogCR_pderiv_subst
import Theorems.hex_7f.hex_ee.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_dVar_eq
import Theorems.hex_34.hex_85.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_ev_pt_dF
import Theorems.hex_81.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_pderiv_upG_ne
import Theorems.hex_af.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_pderiv_upG_same
import Theorems.hex_28.hex_15.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqDer_subst_exp_eval_two
import Theorems.hex_0b.hex_97.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_expPt_eq
import Theorems.hex_26.hex_34.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_lin_const
import Theorems.hex_48.hex_1d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_const
import Theorems.hex_1f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEq_upG_subst
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_1f.hex_ef.Thm_Formalism_L2_FormalSeriesBounds_exDer_holds
import Theorems.hex_8d.hex_87.Thm_Formalism_L2_FormalSeriesBounds_germIIM_holds
import Theorems.hex_4f.hex_cd.Thm_Formalism_L2_FormalSeriesBounds_germII_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) (d : ℕ) {I : Fin 2 → Type} [∀ g, Fintype (I g)] (u : ∀ g, I g → Fin dd → C)
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution (hu : ∀ g c i, V.Ge 0 (u g c i)) : DerAt V (rawU Y d u) := by
  intro g k
  have hvI : ∀ i, V.Ge 0 ((rawU Y d u).u (1 - g) k i) := fun i => hu (1 - g) k i
  have hE0 : ∀ q : Fin 2 × Fin dd, MvPowerSeries.constantCoeff ((rawU Y d u).expPt q.1 q.2) = 0 := fun q => by
    rw [expPt_eq]
    exact upG_const _ (constantCoeff_subst_zero (lin_const (rawU Y d u) q.1) (constantCoeff_rawUnit_exp Y d u q.2))
  have hES := MvPowerSeries.hasSubst_of_constantCoeff_zero hE0
  have hd : ∀ (g' : Fin 2) (j : Fin dd), MvPowerSeries.pderiv C (⟨1 - g, k⟩ : WV I) ((rawU Y d u).expPt g' j) =
      if g' = 1 - g then MvPowerSeries.subst ((rawU Y d u).expPt (1 - g)) (un1 (Y.dF ((rawU Y d u).u (1 - g) k) j))
      else 0 := by
    intro g' j
    split_ifs with hg
    · rw [hg, expPt_eq, pderiv_upG_same, pderiv_expG_U Y d u (exDer_holds Y) (1 - g) k j,
        upG_subst (1 - g) (a := (rawU Y d u).expG (1 - g))
          (fun i => constantCoeff_subst_zero (lin_const (rawU Y d u) (1 - g)) (constantCoeff_rawUnit_exp Y d u i))]
      congr 1
      funext i
      exact (expPt_eq _ _ _).symm
    · rw [expPt_eq, pderiv_upG_ne (1 - g) g' hg k]
  have hch : MvPowerSeries.pderiv C (⟨1 - g, k⟩ : WV I)
      (MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (rawU Y d u).expPt q.1 q.2) Y.h) =
      ∑ j, MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (rawU Y d u).expPt q.1 q.2)
          (MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) *
        MvPowerSeries.subst ((rawU Y d u).expPt (1 - g)) (un1 (Y.dF ((rawU Y d u).u (1 - g) k) j)) := by
    rw [Formalism.G.LogCR.pderiv_subst hE0, Fintype.sum_prod_type, Finset.sum_eq_single (1 - g)]
    · simp only [hd, if_true]
    · intro g' _ hg'
      simp only [hd, if_neg hg', mul_zero, Finset.sum_const_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  set J : PS C 2 dd := (∑ j, ev (n := 2) ![pt C dd (1 - g)] (Y.dF ((rawU Y d u).u (1 - g) k) j) *
      MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) + ev (n := 2) ![pt C dd g] (Y.sgP ((rawU Y d u).u (1 - g) k))
    with hJd
  have hsubD : MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (rawU Y d u).expPt q.1 q.2)
      (∑ j, ev (n := 2) ![pt C dd (1 - g)] (Y.dF ((rawU Y d u).u (1 - g) k) j) *
        MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) =
      ∑ j, MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (rawU Y d u).expPt q.1 q.2)
          (MvPowerSeries.pderiv C ((1 - g : Fin 2), j) Y.h) *
        MvPowerSeries.subst ((rawU Y d u).expPt (1 - g)) (un1 (Y.dF ((rawU Y d u).u (1 - g) k) j)) := by
    rw [← MvPowerSeries.coe_substAlgHom hES, map_sum, MvPowerSeries.coe_substAlgHom]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPowerSeries.subst_mul hES, subst_exp_eval_two _ hE0, mul_comm]
  have hJ : IntS V J := by
    have hg2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases hg2 g with rfl | rfl
    · have h := germII_holds Y _ hvI
      convert h using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ev_pt_dF]
      rfl
    · have h := germIIM_holds Y _ hvI
      convert h using 2
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ev_pt_dF]
      rfl
  refine ⟨J, hJ, ?_⟩
  rw [dVar_eq]
  show MvPowerSeries.pderiv C _ (((Y.k : ℕ) : C) •
    MvPowerSeries.subst (fun q : Fin 2 × Fin dd => (rawU Y d u).expPt q.1 q.2) Y.h) = _
  rw [Derivation.map_smul, hch, ← hsubD, hJd, MvPowerSeries.subst_add hES, subst_exp_eval_two _ hE0, rawU_sg Y d u,
    add_sub_cancel_right]
  rfl
end Formalism.L2.FormalSeriesBounds.CEqGen
