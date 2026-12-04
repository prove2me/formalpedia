-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.root_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:50:23.922797+00:00
-- url     : https://prove2.me/submissions/9879950b-7787-4bb8-9b2a-78364af6b506

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_91.hex_35.Thm_Formalism_L2_SG_Pf_AlTieLG_not_prime_of_root
import Theorems.hex_84.hex_b2.Thm_Formalism_L2_SG_Pf_AlTieLG_root_of_twoOver
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_56.hex_c9.Thm_Formalism_L2_SG_Pf_AlTieEta_twoOver_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (p : PlF D) {θ : D.host.E} {c tr nm : 𝓞 D.host.F}
variable {p}
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution (h : ThetaAt p θ c tr nm) :
    (∃ β : p.adicCompletion D.host.F, β ^ 2 - iotaR p tr * β + iotaR p nm = 0) ↔
      ¬ (p.asIdeal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime :=
  ⟨fun ⟨β, hβ⟩ => not_prime_of_root h β hβ, fun hn => root_of_twoOver h ((twoOver_iff p).2 hn)⟩
end Formalism.L2.SG.Pf.AlTieLG
