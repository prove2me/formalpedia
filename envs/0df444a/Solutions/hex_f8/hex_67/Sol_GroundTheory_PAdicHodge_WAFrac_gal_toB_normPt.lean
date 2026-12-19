-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.gal_toB_normPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:13:51.554427+00:00
-- url     : https://prove2.me/submissions/09ae9d38-a4f9-4467-9b19-56894bf8fedc

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_38.hex_19.Thm_GroundTheory_PAdicHodge_TeichLift_map_normPt
import Theorems.hex_d7.hex_e7.Thm_GroundTheory_PAdicHodge_WittTilt_toB_algebraMap
import Theorems.hex_18.hex_7d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_TeichIso___teich_ea1fffef6204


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
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (P : (𝓣).Pt) :
    (galIso σ).toB ((𝓣).normPt P.2) = (𝓣).normPt (galPt σ P).2 :=
  (𝓣).map_normPt ((galIso σ).ψ : WC p →+* WC p) (galIso σ).g (fun x => (galIso σ).red_ψ x)
    (galIso σ).ψ_π (fun c => (galIso σ).ψ_teich c) ((galIso σ).toB : (𝓣).B →+* (𝓣).B)
    (fun x => (galIso σ).toB_algebraMap x) P.2 (galPt σ P).2 rfl
end GroundTheory.PAdicHodge.WAFrac
