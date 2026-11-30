-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.blockOneHom_mem_maxCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:15:13.700789+00:00
-- url     : https://prove2.me/submissions/3432cb47-0b6b-4d94-a78c-efdf5a602367

import Mathlib
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_25.hex_a4.Def_GroundTheory_AutomorphicForms_ReductionBlock
import Definitions.hex_2b.hex_ad.Def_GroundTheory_AutomorphicForms_ReductionDirichlet
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Theorems.hex_36.hex_1c.Thm_GroundTheory_Automorphic_Reduction_infAt_blockOneHom
import Theorems.hex_b1.hex_4b.Thm_GroundTheory_Automorphic_Reduction_finAt_blockOneHom
import Theorems.hex_05.hex_0f.Thm_GroundTheory_Automorphic_Reduction_blockOneHom_mem_archCompact
import Theorems.hex_bb.hex_3e.Thm_GroundTheory_Automorphic_Reduction_blockOneHom_mem_integralGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution {m : ℕ} {k : AdelicGLn.AdelicGL K m} (hk : k ∈ maxCompact) :
    blockOneHom k ∈ maxCompact (n := m + 1) :=
  ⟨fun w => by rw [infAt_blockOneHom]; exact blockOneHom_mem_archCompact w (hk.1 w),
    fun v => by rw [finAt_blockOneHom]; exact blockOneHom_mem_integralGL v (hk.2 v)⟩
end GroundTheory.Automorphic.Reduction
