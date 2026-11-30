-- Prove2me | solution 1 for Formalism.MainNotions.J.cc_lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:28.803057+00:00
-- url     : https://prove2.me/submissions/eec83e76-6983-4dcb-a327-c31075b997ef

import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp
import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Theorems.hex_e5.hex_02.Thm_Formalism_MainNotions_J_cc_l
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
section G1
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
private theorem cc_subst_lemma {R : Type} [CommRing R] {υ : Type} {a : MvPowerSeries υ R}
    (ha : MvPowerSeries.constantCoeff a = 0) {f : PowerSeries R} (hf0 : PowerSeries.constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (PowerSeries.subst a f) = 0 := by
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst hs]
  refine (finsum_congr fun d => ?_).trans finsum_zero
  rcases d with _ | d
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf0, zero_smul]
  · rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow (Nat.succ_ne_zero d), smul_zero]
end G1
section Lin
variable {Z E Kap : Type} {R : Type} [CommRing R]
end Lin
end Formalism.MainNotions.J
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
namespace Formalism.MainNotions.J
theorem _root_.solution {a : MvPowerSeries σ ℂ_[p]} (ha : constantCoeff a = 0) : constantCoeff (g.lg a) = 0 :=
  cc_subst_lemma ha (cc_l g)
end Formalism.MainNotions.J
