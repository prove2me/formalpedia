-- Prove2me | solution 1 for Formalism.L2.S.Pv.MSOrdP.msOrd_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:04:06.332726+00:00
-- url     : https://prove2.me/submissions/32616c9e-40fb-4ce4-8dc5-a2c977c99efe

import Mathlib
import Definitions.hex_ef.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyMS
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValVolOrdFull
import Definitions.hex_c4.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcValDiffProd
import Definitions.hex_ec.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MSOrdP
import Theorems.hex_16.hex_76.Thm_Formalism_L2_S_Pv_MSOrdP_dimension_exponent_real
import Theorems.hex_05.hex_69.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_ne_bot
import Theorems.hex_35.hex_0c.Thm_Formalism_L2_SG_Pf_NcVal_absV_dV
import Theorems.hex_1b.hex_4d.Thm_Formalism_L2_SG_Pf_NcVal_volOrdV_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.MSOrdP
open Formalism.L2.SG.LocVol Formalism.L2.SG.Pf.Carrier.EnergyConst Formalism.L2.SG.Pf.Carrier.EnergyMS
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.S.Pv.MSOrdP
theorem _root_.solution : MSOrd := by
  intro D X u u' ψ hψ hs v hv
  have h := Formalism.L2.SG.Pf.NcVal.volOrdV_holds X u u' ψ hψ hs v hv
  rw [Formalism.L2.SG.Pf.NcVal.absV_dV] at h
  have hn0 : ((Ideal.absNorm (v.maxPowDividing (differentIdeal ℤ (𝓞 X.B.I.F))) : ℕ) : ℝ) ≠ 0 := by
    have hI : v.maxPowDividing (differentIdeal ℤ (𝓞 X.B.I.F)) ≠ ⊥ := by
      unfold HeightOneSpectrum.maxPowDividing
      exact pow_ne_zero _ v.ne_bot
    exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.1 hI)
  have hc : ((Ideal.absNorm (v.maxPowDividing (differentIdeal ℤ (𝓞 X.B.I.F))) : ℕ) : ℝ)⁻¹ ^
      (-(((D.R.rS : ℝ) + 1) * (8 * (D.R.rS : ℝ) ^ 2 + 10 * D.R.rS + 3) / 3)) = dN X v ^ e1 D := by
    rw [← dimension_exponent_real D, Real.inv_rpow (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _), inv_inv,
      Real.rpow_natCast]
    rfl
  rw [hc] at h
  have hpos : (0 : ℝ) < dN X v := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn0)
  have hZ : ZZX X u u' ψ v ≠ 0 := by
    intro h0
    rw [h0, div_zero] at h
    have : (0 : ℝ) < dN X v ^ e1 D := pow_pos hpos _
    linarith
  rw [div_eq_iff hZ] at h
  exact h
end Formalism.L2.S.Pv.MSOrdP
