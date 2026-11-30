-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.annMap_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:29:50.344771+00:00
-- url     : https://prove2.me/submissions/cbafbe89-75f2-42ec-a74e-e73155eb6942

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn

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
theorem _root_.solution (b : T.AnnCore ρ0 σ0) :
    G.annMap (b : T.Ann ρ0 σ0) = ((G.coreMap b : T.AnnCore ρ0 σ0) : T.Ann ρ0 σ0) :=
  Completion.mapRingHom_coe G.uniformContinuous_coreMap.continuous b
end GroundTheory.PAdicHodge.TeichLift.TeichIso
