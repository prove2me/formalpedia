-- Prove2me | solution 1 for GroundTheory.ProfCoh.d_coconeMkSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:45:15.088542+00:00
-- url     : https://prove2.me/submissions/e5b50cb9-cf23-489f-befd-9fe92b2d7acd

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse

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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (x : K.X (n + 1)) (y : L.X n) :
    ((mappingCoconeNat f).d (n + 1) (n + 1 + 1)).hom (coconeMkSucc f x y) =
      coconeMkSucc f ((K.d (n + 1) (n + 1 + 1)).hom x) ((f.f (n + 1)).hom x - (L.d n (n + 1)).hom y) := by
  rw [mappingCoconeNat_d]
  refine Prod.ext rfl ?_
  change (f.f (n + 1)).hom x + -(L.d n (n + 1)).hom y = (f.f (n + 1)).hom x - (L.d n (n + 1)).hom y
  exact (sub_eq_add_neg _ _).symm
end GroundTheory.ProfCoh
