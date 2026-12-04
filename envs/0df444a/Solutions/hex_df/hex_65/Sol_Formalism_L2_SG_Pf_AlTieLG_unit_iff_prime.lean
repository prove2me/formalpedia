-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.unit_iff_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:01:40.384422+00:00
-- url     : https://prove2.me/submissions/9832e00c-c523-4dea-96da-7dfb9e819620

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_7c.hex_bc.Thm_Formalism_L2_SG_Pf_AlTieLG_field_iff_noRoot
import Theorems.hex_0c.hex_1e.Thm_Formalism_L2_SG_Pf_AlTieLG_thetaAt_exists
import Theorems.hex_cb.hex_f4.Thm_Formalism_L2_SG_Pf_AlTieLG_root_iff
import Theorems.hex_85.hex_6e.Thm_Formalism_L2_SG_Pf_AlTieLG_quadAlg_tens
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {D : D7} {p : PlF D} {θ : D.host.E} {c tr nm : 𝓞 D.host.F}
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution (p : PlF D) :
    (∀ z : p.adicCompletion D.host.F ⊗[D.host.F] D.host.E, z ≠ 0 → IsUnit z) ↔
      (p.asIdeal.map (algebraMap (𝓞 D.host.F) (𝓞 D.host.E))).IsPrime := by
  obtain ⟨θ, c, tr, nm, h⟩ := thetaAt_exists p
  rw [field_iff_noRoot (quadAlg_tens h), root_iff h, not_not]
end Formalism.L2.SG.Pf.AlTieLG
