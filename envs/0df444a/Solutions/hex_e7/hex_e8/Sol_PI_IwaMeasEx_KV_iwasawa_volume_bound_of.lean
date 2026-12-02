-- Prove2me | solution 1 for PI.IwaMeasEx.KV.iwasawa_volume_bound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:24:22.430252+00:00
-- url     : https://prove2.me/submissions/885bc45c-b93e-4a1f-a311-8fbe091595e4

import Definitions.hex_2e.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ParabolicFundamentalDomain
import Definitions.hex_e7.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_IwasawaVolumeBoundOf
import Theorems.hex_f6.hex_c8.Thm_PI_IwaMeasEx_KV_ofReal_mul_le
import Theorems.hex_9d.hex_60.Thm_PI_IwaMeasEx_KV_rd_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.KV
open MeasureTheory
open scoped ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.DensDefs Formalism.L2.S.S7.WittLeviSubgroups
  Formalism.L2.S.S7.PositiveOrthantChangeOfVariables
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
open PI.IwaMeasEx.Sk
namespace PI.IwaMeasEx.KV
theorem _root_.solution (G : GPred) (hEx : StepEx G) (hB : StepB G) (hC : StepC G) (hD : StepD G)
    (hE : StepE G) (hL : LPos) (hF : StepF) : IwasawaVolumeBound := by
  intro X n₀ A J hH c D hmul hT μK μN μM cIw FN FM Om VM pK pN pM pI pF pL
  obtain ⟨sc, hs0, hsT, -, -, -, -, hG⟩ :=
    hEx X n₀ A J hH c D hmul hT ⟨μK, μN, μM, cIw, FN, FM, Om, VM, pK, pN, pM, pI, pF, pL⟩
  have hb := hB X n₀ A J hH c D _ sc hG
  have hc := hC X n₀ A J hH c D _ sc hG
  obtain ⟨hv0, hd⟩ := hD X n₀ A J hH c D _ sc hG
  have he := hE X n₀ A J hH c D _ sc hG
  have hl := hL X n₀ A J hH
  have hf := hF X n₀ A J hH c hl
  change cIw * sc.s = _ at hb
  change sc.sN * μN FN ≤ _ at hc
  change sc.sM * VM = _ at hd
  have hfin : X.I.muA X.μf X.fund ≠ ⊤ := hH.2.1
  have hgR : 0 ≤ sc.vU0 * gRatio X J :=
    mul_nonneg hv0.le (mul_nonneg (Real.rpow_nonneg (rd_nonneg X) _) hl.le)
  rw [← ENNReal.mul_le_mul_iff_left hs0 hsT]
  calc cIw * μN FN * VM * sc.s = (cIw * sc.s) * (μN FN * VM) := by ring
    _ = ENNReal.ofReal (cIG X J c) * ((sc.sN * μN FN) * (sc.sM * VM)) := by rw [hb]; ring
    _ ≤ ENNReal.ofReal (cIG X J c) * (ENNReal.ofReal (nBound X J c) *
          ENNReal.ofReal ((∏ i, glG X (c.blocksFun i)) * sc.vU0)) := by
        rw [hd]; gcongr
    _ ≤ ENNReal.ofReal (cIG X J c * (nBound X J c * ((∏ i, glG X (c.blocksFun i)) * sc.vU0))) :=
        le_trans (by gcongr; exact ofReal_mul_le _ _) (ofReal_mul_le _ _)
    _ ≤ ENNReal.ofReal (gRatio X J * Formalism.L2.S.S7.DensityConstant.densityConstant X J c * sc.vU0) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show cIG X J c * (nBound X J c * ((∏ i, glG X (c.blocksFun i)) * sc.vU0)) =
          (cIG X J c * nBound X J c * (∏ i, glG X (c.blocksFun i))) * sc.vU0 by ring]
        exact mul_le_mul_of_nonneg_right hf hv0.le
    _ = ENNReal.ofReal (sc.vU0 * gRatio X J) * ENNReal.ofReal (Formalism.L2.S.S7.DensityConstant.densityConstant X J c) := by
        rw [← ENNReal.ofReal_mul hgR]; congr 1; ring
    _ = ENNReal.ofReal (X.I.vol X.μf X.fund * Formalism.L2.S.S7.DensityConstant.densityConstant X J c) * sc.s := by
        rw [← he, AutInst.vol, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
        ring
end PI.IwaMeasEx.KV
