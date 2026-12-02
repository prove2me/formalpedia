-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_pderiv_frobTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:16.354156+00:00
-- url     : https://prove2.me/submissions/8865392e-6078-438a-848d-86ac2ed78c81

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv
import Theorems.hex_22.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_coeff_frobTw
import Theorems.hex_99.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_natCast_of_dvd
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
import Theorems.hex_e6.hex_f8.Thm_ReciprocityTheory_PGsh_Up_MulStable_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution {σ : Type} {c : MvPowerSeries σ C} (hc : IntS V c) (s : σ) :
    MMS V (MvPowerSeries.pderiv C s (frobTw V.l c)) := by
  intro μ
  rw [MvPowerSeries.coeff_pderiv, coeff_frobTw]
  split_ifs with h
  · have hs := h s
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hs
    have : ((μ s : C) + 1) = ((μ s + 1 : ℕ) : C) := by push_cast; ring
    rw [this]
    exact mm_mul_ge' (VF.Ge.pow (hc _) _) (mm_natCast_of_dvd hs)
  · rw [zero_mul]
    exact mm_zero
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
