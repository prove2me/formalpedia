-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.tder_addP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:30:09.193876+00:00
-- url     : https://prove2.me/submissions/e9ac25dc-c73f-4f79-b1d0-bc2141ede2ed

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_79.hex_72.Thm_GlobalTheory_RowLaw_GaugeDeriv_subst_subst
import Theorems.hex_5c.hex_08.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_add
import Theorems.hex_e7.hex_51.Thm_GlobalTheory_RowLaw_GaugeDeriv_tder_subst
import Theorems.hex_02.hex_b7.Thm_GlobalTheory_RowLaw_GaugeDeriv_cc_slg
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
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ] {Y : RawChart C d I κ}
variable (R : RLaw Y V)
include R
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution [Fintype τ] {a b : κ → MvPowerSeries τ C} (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0) {p : τ → MvPowerSeries υ C} (hp : ∀ s, constantCoeff (p s) = 0)
    (w : τ → MvPowerSeries υ C) (i : κ) :
    tder p w (addP Y a b i) =
      tder (fun x => subst (fun i => subst p (a i)) (Y.lg x) + subst (fun i => subst p (b i)) (Y.lg x))
        (fun x => tder (fun i => subst p (a i)) (fun i => tder p w (a i)) (Y.lg x) +
          tder (fun i => subst p (b i)) (fun i => tder p w (b i)) (Y.lg x)) (Y.ex i) := by
  unfold addP
  rw [tder_subst hp w (fun x => by rw [map_add, cc_slg R ha, cc_slg R hb, add_zero])]
  simp only [subst_add (hasSubst_of_constantCoeff_zero hp), subst_subst ha hp, subst_subst hb hp, tder_add hp,
    tder_subst hp w ha, tder_subst hp w hb]
end GlobalTheory.RowLaw.GaugeDeriv
