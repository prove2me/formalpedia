-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.extMap_fProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:17:33.235073+00:00
-- url     : https://prove2.me/submissions/fb4df17b-6f6b-4ea0-b3cf-75b7fb80d445

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_fb.hex_a7.Thm_GroundTheory_PAdicHodge_WAFrac_extMap_normPtExt
import Theorems.hex_ac.hex_ee.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_map_prod
import Theorems.hex_94.hex_75.Thm_GroundTheory_PAdicHodge_WAFrac_ptInf_g
import Theorems.hex_8a.hex_8b.Thm_GroundTheory_PAdicHodge_WAFrac_fInf_g
import Theorems.hex_90.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_continuous_extMap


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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (P0 : (𝓣).Pt) (ρ0 : Set.Ioo (0 : ℝ) 1) :
    (galIso σ).extMap ρ0 (fInf P0 ρ0).prod = (fInfGal σ P0 ρ0).prod :=
  InfProd.map_prod _ _ _ ((galIso σ).continuous_extMap) fun n => by
    rw [fInf_g]
    show _ = (ptInf _ _ _ _ _ ρ0).g n
    rw [ptInf_g, extMap_normPtExt]
end GroundTheory.PAdicHodge.WAFrac
