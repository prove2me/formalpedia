-- Prove2me | solution 1 for GlobalTheory.ActionLimit.actCv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:50.853139+00:00
-- url     : https://prove2.me/submissions/77e33249-2457-45d2-a50f-e3592865b85f

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_39.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ActionConvergesLadicCauchyAndStar
import Theorems.hex_31.hex_4e.Thm_GlobalTheory_ActionLimit_low_of_int
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_ActionLimit_low_zero
import Theorems.hex_cc.hex_6a.Thm_GlobalTheory_ActionLimit_low_ev_sub
import Theorems.hex_85.hex_e7.Thm_GlobalTheory_ActionLimit_act_small
import Theorems.hex_fa.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_Van_const
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_f2.hex_f6.Thm_GlobalTheory_GaugeAdjoint_const_two
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds Formalism.L2.Pj GlobalTheory.RowLaw ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.ActionLimit
open MvPowerSeries GlobalTheory.GaugeAdjoint
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd)
namespace GlobalTheory.ActionLimit
theorem _root_.solution (a : ℕ → O) (ha : ∀ n, ∃ y, a (n + 1) - a n = (V.l : O) ^ n * y) : ActCv Y a := by
  intro N i μ
  obtain ⟨n0, hn0⟩ := act_small Y μ.degree N
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨y, hy⟩ := ha n
  have e1 : Y.B.A.act (a (n + 1)) = addOf Y.B.G.F (Y.B.A.act (a n)) (Y.B.A.act ((V.l : O) ^ n * y)) := by
    have := Y.B.A.add_act (a n) ((V.l : O) ^ n * y)
    rwa [← hy, add_sub_cancel, hy] at this
  have e0 : Y.B.A.act (a n) = addOf Y.B.G.F (Y.B.A.act (a n)) (Y.B.A.act 0) := by
    have := Y.B.A.add_act (a n) 0
    rwa [add_zero] at this
  have h : Low V μ.degree (0 + N) (addOf Y.B.G.F (Y.B.A.act (a n)) (Y.B.A.act ((V.l : O) ^ n * y)) i -
      addOf Y.B.G.F (Y.B.A.act (a n)) (Y.B.A.act 0) i) := by
    refine low_ev_sub (const_two (Y.B.A.const _) (Y.B.A.const _))
      (const_two (Y.B.A.const _) (Y.B.A.const _)) (fun j s => ?_) (low_of_int (Y.intF i) _)
    fin_cases j
    · exact ⟨low_of_int (Y.intAct _ s) _, low_of_int (Y.intAct _ s) _, by simpa using low_zero _ _⟩
    · exact ⟨low_of_int (Y.intAct _ s) _, low_of_int (Y.intAct _ s) _, hn0 n hn y s⟩
  rw [← e1, ← e0, zero_add] at h
  rw [← map_sub]
  exact h μ le_rfl
end GlobalTheory.ActionLimit
