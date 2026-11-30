-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_prodComplex_d_hom_apply__e6c3fe13ab77
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:58:34.303136+00:00
-- url     : https://prove2.me/submissions/d6662c31-543c-4878-8c50-f3e690d7731f

import Mathlib
import Definitions.hex_52.hex_f9.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs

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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
variable (M N : CochainComplex (ModuleCat.{u} k) ℕ)
namespace GroundTheory.ProfCoh
theorem _root_.solution (i j : ℕ) (x : (prodComplex M N).X i) :
    ((prodComplex M N).d i j).hom x =
      (((M.d i j).hom x.1, (N.d i j).hom x.2) : M.X j × N.X j) := by
  by_cases h : i + 1 = j
  · subst h
    exact prodComplex_d_hom_apply M N i x
  · rw [(prodComplex M N).shape i j h, M.shape i j h, N.shape i j h]
    rfl
end GroundTheory.ProfCoh
