-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iota_periodT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:11:49.216618+00:00
-- url     : https://prove2.me/submissions/5b6923d0-dad5-4290-8762-7fdf6820eb62

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Theorems.hex_fb.hex_c9.Thm_GroundTheory_PAdicHodge_ACris_iotaQ_log
import Theorems.hex_03.hex_9e.Thm_GroundTheory_PAdicHodge_ACris_toBDeRhamPlus_factorial_mul_dpow
import Theorems.hex_31.hex_41.Thm_GroundTheory_PAdicHodge_ACris_coe_dpowZero
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_1e.hex_90.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_evalB_toBDeRhamPlus
import Theorems.hex_99.hex_e0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_ker_evalB
import Theorems.hex_0e.hex_20.Thm_GroundTheory_PAdicHodge_fontaineT_sub_sum_mem
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_4d.hex_cd.Thm_P2M_GroundTheory_PAdicHodge_ACris_eval__iota_3d791609d947
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) :
    iota ℂ_[p] p (periodT hε) = fontaineT ε hε := by
  refine IsPerfectoidField.evalB_ext (K := ℂ_[p]) (p := p) fun m => ?_
  change _root_.AdicCompletion.evalₐ (kerAway ℂ_[p] p) m (iota ℂ_[p] p (periodT hε)) =
    IsPerfectoidField.evalB ℂ_[p] p m (fontaineT ε hε)
  rw [evalₐ_iota, periodT, iotaQ_log]
  have h1 := Ideal.pow_le_pow_right (Nat.le_succ m) (fontaineT_sub_sum_mem hε (m + 1))
  rw [← IsPerfectoidField.ker_evalB, RingHom.mem_ker, map_sub, sub_eq_zero] at h1
  rw [h1, ← IsPerfectoidField.evalB_toBDeRhamPlus]
  congr 1
  rw [map_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [logTermZero]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one,
    SubringClass.coe_natCast, coe_dpowZero]
  rw [mul_assoc, map_mul, toBDeRhamPlus_factorial_mul_dpow, map_pow, map_neg, map_one, muBdR,
    add_comm 1 n]
  have e : algebraMap ℚ 𝔹 ((-1) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) =
      (-1) ^ n * algebraMap ℚ 𝔹 (1 / (n + 1 : ℚ)) := by
    rw [← map_one (algebraMap ℚ 𝔹), ← map_neg, ← map_pow, ← map_mul]
    congr 1
    push_cast
    ring
  rw [e]
  ring
end GroundTheory.PAdicHodge.ACris
