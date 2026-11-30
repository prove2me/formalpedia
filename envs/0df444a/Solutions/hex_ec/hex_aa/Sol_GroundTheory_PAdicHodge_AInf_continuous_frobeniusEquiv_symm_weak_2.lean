-- Prove2me | solution 2 for GroundTheory.PAdicHodge.AInf.continuous_frobeniusEquiv_symm_weak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T04:47:42.063485+00:00
-- url     : https://prove2.me/submissions/862bb3ee-d583-489e-9be0-dabb0063db20

import Mathlib
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_0b.hex_79.Def_GroundTheory_PAdicHodge_AInfTopology
import Theorems.hex_78.hex_f2.Thm_GroundTheory_PAdicHodge_AInf_weakTopology_eq_adicTopology
import Theorems.hex_e5.hex_41.Thm_Ideal_continuous_of_map_le
import Theorems.hex_44.hex_d6.Thm_GroundTheory_PAdicHodge_AInf_map_frobeniusEquiv_symm_span_p_teichmuller_pow
import Theorems.hex_01.hex_0a.Thm_GroundTheory_PAdicHodge_AInf_pow_ne_zero_of_norm
import Theorems.hex_ba.hex_66.Thm_GroundTheory_PAdicHodge_AInf_norm_pow_p_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open WittVector Filter Topology
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.AInf
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
namespace GroundTheory.PAdicHodge.AInf
theorem _root_.solution (ϖ : 𝒪♭) (hϖ0 : ϖ ≠ 0) (hϖ1 : ‖ϖ‖ < 1) :
    @Continuous (AInf K p) (AInf K p) (weakTopology K p) (weakTopology K p) (φ).symm := by
  have h := Ideal.continuous_of_map_le (φ).symm
    (map_frobeniusEquiv_symm_span_p_teichmuller_pow ϖ).le
  rwa [← weakTopology_eq_adicTopology ϖ hϖ0 hϖ1,
    ← weakTopology_eq_adicTopology (ϖ ^ p) (pow_ne_zero_of_norm ϖ hϖ0)
      (norm_pow_p_lt_one ϖ hϖ1)] at h
end GroundTheory.PAdicHodge.AInf
