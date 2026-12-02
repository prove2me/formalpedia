-- Prove2me | solution 1 for GroundTheory.ProfCoh.decompHomS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:08:46.016253+00:00
-- url     : https://prove2.me/submissions/6cc73bfb-e370-4e02-928e-2e5738ed98ab

import Mathlib
import Definitions.hex_7c.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_InnerConj
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_98.hex_87.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_LocalMaps
import Theorems.hex_12.hex_88.Thm_GroundTheory_ProfCoh_decompHom_comp_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
open NumberField IsDedekindDomain
variable {K Ω Kv Ωv : Type u} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  [Field Kv] [Field Ωv] [Algebra K Kv] [Algebra Kv Ωv] [Algebra K Ωv] [IsScalarTower K Kv Ωv]
namespace GroundTheory.ProfCoh
theorem _root_.solution (S : Set (HeightOneSpectrum (𝓞 K))) (ι : Ω →ₐ[K] Ωv) :
    decompHomS Kv S ι =
      (AlgEquiv.restrictNormalHom (maxUnramifiedOutside K Ω S)).comp (decompHom Kv ι) :=
  decompHom_comp_val ι _
end GroundTheory.ProfCoh
