-- Prove2me | solution 1 for ReciprocityTheory.Cheb.tendsto_log_one_div_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T13:45:33.680668+00:00
-- url     : https://prove2.me/submissions/c62984dd-d711-487c-8a5a-def64a66e238

import Definitions.hex_44.hex_d0.Def_ReciprocityTheory_Chebotarev_CycStatement
import Definitions.hex_eb.hex_e8.Def_ReciprocityTheory_Chebotarev_CasimirPowerSurjectiveSymmetric
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_Chebotarev_NoWind
import Definitions.hex_8a.hex_60.Def_ReciprocityTheory_Chebotarev_CycOrth
import Definitions.hex_17.hex_80.Def_ReciprocityTheory_Chebotarev_CycTail
import Definitions.hex_b8.hex_e9.Def_ReciprocityTheory_Chebotarev_ChebyshevLambdaSubPsiBounded
import Definitions.hex_fb.hex_8e.Def_ReciprocityTheory_Chebotarev_SummableGfun
import Definitions.hex_0a.hex_be.Def_ReciprocityTheory_Chebotarev_PowerSeriesDiagonalLinear
import Definitions.hex_77.hex_2d.Def_ReciprocityTheory_Chebotarev_TendstoLogOneDivSubOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
namespace ReciprocityTheory.Cheb
theorem _root_.solution :
    Tendsto (fun s : ℝ => Real.log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  have h0 : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun s : ℝ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_sub_right 1).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
      simpa using hs
  exact (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h0)).congr
    (fun s => by simp only [Function.comp_apply, one_div])
end ReciprocityTheory.Cheb
