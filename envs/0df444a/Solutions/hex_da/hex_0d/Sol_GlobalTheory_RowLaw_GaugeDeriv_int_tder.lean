-- Prove2me | solution 1 for GlobalTheory.RowLaw.GaugeDeriv.int_tder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:51.755412+00:00
-- url     : https://prove2.me/submissions/07c46ffc-e4e2-4cb4-b78d-c615f6e33497

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_2f.hex_54.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogChain
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_a5.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GaugeDerivEqPairingOfIntegralGaugedLaw
import Theorems.hex_04.hex_8a.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_mul
import Theorems.hex_4c.hex_d6.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_sum
import Theorems.hex_93.hex_ad.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_subst
import Theorems.hex_bd.hex_20.Thm_GlobalTheory_RowLaw_GaugeDeriv_int_pderiv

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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw GlobalTheory.RowLaw.GaugeDeriv
variable {C : Type} [Field C] {V : VF C} {σ τ υ : Type}
variable [Fintype σ] {p : σ → MvPowerSeries τ C} (hp : ∀ s, constantCoeff (p s) = 0) (w : σ → MvPowerSeries τ C)
include hp
namespace GlobalTheory.RowLaw.GaugeDeriv
theorem _root_.solution (hpi : ∀ s, IntS V (p s)) (hw : ∀ s, IntS V (w s)) {f : MvPowerSeries σ C} (hf : IntS V f) :
    IntS V (tder p w f) :=
  int_sum fun s _ => int_mul (int_subst hp hpi (int_pderiv hf s)) (hw s)
end GlobalTheory.RowLaw.GaugeDeriv
