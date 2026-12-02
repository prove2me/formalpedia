-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_dA_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:11:06.599168+00:00
-- url     : https://prove2.me/submissions/1dfeb7da-664f-4273-bb02-2a1fbe05f265

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_6e.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_first_then_zero
import Theorems.hex_fa.hex_e2.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_integral_first_zero_points
import Theorems.hex_3f.hex_b5.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_E_D_cobd
import Theorems.hex_5a.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_maximal_eval_second_constant
import Theorems.hex_cb.hex_78.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mms_pderiv_frobTw
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_cd.hex_14.Thm_Formalism_L2_FormalSeriesBounds_Agr_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_35.hex_df.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_add
import Theorems.hex_e2.hex_53.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_ev_of
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution (hc : IntS V c) (hlin : ∀ j : Fin dd, V.MM (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 1), j) 1) A))
    (hfe : ∀ μ, V.MM (MvPowerSeries.coeff μ (cobd G.F A - frobTw V.l c))) (j : Fin dd) :
    MMS V (∑ r, MvPowerSeries.pderiv C ((0 : Fin 1), r) A *
      ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (MvPowerSeries.pderiv C ((1 : Fin 2), j) (G.F r))) := by
  have h1 : MMS V (ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd)
      (MvPowerSeries.pderiv C ((1 : Fin 2), j) (cobd G.F A - frobTw V.l c))) :=
    MMS.ev_of constant_zero_first_then_zero integral_first_zero_points ((show MMS V (cobd G.F A - frobTw V.l c) from hfe).pderiv _)
  have h2 : MMS V (ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd)
      (MvPowerSeries.pderiv C ((1 : Fin 2), j) (frobTw V.l c))) :=
    MMS.ev_of constant_zero_first_then_zero integral_first_zero_points (mms_pderiv_frobTw hc _)
  have hcst : V.MM (MvPowerSeries.constantCoeff (MvPowerSeries.pderiv C ((0 : Fin 1), j) A)) := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_pderiv, zero_add]
    simpa using hlin j
  have h3 := maximal_eval_second_constant (dd := dd) hcst
  rw [map_sub, ev_sub constant_zero_first_then_zero, E_D_cobd] at h1
  have e : ∀ (S X Y : PS C 1 dd), S = (S - X - Y) + Y + X := fun S X Y => by ring
  rw [e (∑ r, _) _ _]
  exact (h1.add h2).add h3
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
