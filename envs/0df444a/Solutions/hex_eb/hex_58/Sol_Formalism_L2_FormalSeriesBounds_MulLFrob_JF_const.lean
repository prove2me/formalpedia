-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.MulLFrob.JF_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:16:16.076596+00:00
-- url     : https://prove2.me/submissions/a7410600-e826-4989-ab72-de1a6d380c88

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_06.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_pderiv_pt
import Theorems.hex_f1.hex_d5.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_constant_zero_first_then_zero
import Theorems.hex_72.hex_94.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constantCoeff_ev
import Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.MulLFrob
theorem _root_.solution (G : FGLaw C dd) (k i : Fin dd) :
    constantCoeff (JF G k i) = if k = i then 1 else 0 := by
  unfold JF
  rw [constantCoeff_ev constant_zero_first_then_zero]
  have hA : Z0 (![(0 : Pt C 1 dd), pt C (n := 1) dd 0] : Fin 2 → Pt C 1 dd) := fun k' j => by
    fin_cases k'
    · exact map_zero _
    · exact z0_pt 0 j
  have h := congrArg (pderiv C ((0 : Fin 1), i)) (G.unit k)
  rw [pderiv_eval_pair hA] at h
  have h0 : ∀ j, pderiv C ((0 : Fin 1), i) ((0 : Pt C 1 dd) j) = 0 := fun j => map_zero _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, mul_zero, Finset.sum_const_zero, zero_add,
    pderiv_pt, pderiv_X] at h
  rw [Finset.sum_eq_single i (fun x _ hx => by rw [if_neg (by simp [hx]), mul_zero])
    (fun h' => absurd (Finset.mem_univ i) h'), if_pos rfl, mul_one] at h
  have h2 := congrArg constantCoeff h
  rw [constantCoeff_ev hA] at h2
  rw [h2, Pi.single_apply]
  by_cases hki : k = i
  · subst hki; simp
  · rw [if_neg (fun h' => hki (Prod.mk.inj h').2), if_neg hki, map_zero]
end Formalism.L2.FormalSeriesBounds.MulLFrob
