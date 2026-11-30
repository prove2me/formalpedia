-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.annMap_toAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:42:35.521558+00:00
-- url     : https://prove2.me/submissions/335d5578-0485-439b-86e0-e97397f94ec5

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe
import Theorems.hex_40.hex_c9.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_toAnn
import Theorems.hex_22.hex_45.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_continuous_annMap
import Theorems.hex_69.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annMap_coeAnn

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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T} (G : T.TeichIso)
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution (x : T.RobbaExt ρ0) :
    G.annMap (T.toAnn ρ0 σ0 x) = T.toAnn ρ0 σ0 (G.extMap ρ0 x) :=
  Completion.induction_on x
    (isClosed_eq (G.continuous_annMap.comp T.continuous_toAnn)
      (T.continuous_toAnn.comp Completion.continuous_map))
    fun b => by rw [toAnn_coe, annMap_coeAnn, extMap_coe, toAnn_coe]
end GroundTheory.PAdicHodge.TeichLift.TeichIso
