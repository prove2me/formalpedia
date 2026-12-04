-- Prove2me | solution 1 for GroundTheory.ProfCoh.fixingOfAlgHomEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:53:18.945628+00:00
-- url     : https://prove2.me/submissions/97a2d006-c205-4cbb-9a1c-6ce5e0a66562

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey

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
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
universe u
noncomputable section
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)} (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
namespace GroundTheory.ProfCoh
theorem _root_.solution (σ : fixingOfAlgHom j)
    (z : AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L)) :
    fixingOfAlgHomEquiv j σ z = closureEquivOfAlgHom j (σ.1 ((closureEquivOfAlgHom j).symm z)) :=
  rfl
end GroundTheory.ProfCoh
