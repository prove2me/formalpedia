-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.f_fst_eq_d_snd_of_d_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:58:11.96494+00:00
-- url     : https://prove2.me/submissions/805ad9c4-8d9c-492a-9f42-7165b781382b

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct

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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ} (f : K ⟶ L)
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution {n : ℕ} (p : (mappingCoconeNat f).X (n + 1))
    (hp : ((mappingCoconeNat f).d (n + 1) (n + 1 + 1)).hom p = 0) :
    (f.f (n + 1)).hom p.1 = (L.d n (n + 1)).hom (p.2 : L.X n) := by
  rw [mappingCoconeNat_d] at hp
  have h2 := congrArg Prod.snd hp
  change ((f.f (n + 1)).hom p.1 : L.X (n + 1)) + -(L.d n (n + 1)).hom (p.2 : L.X n) = 0 at h2
  rw [← sub_eq_add_neg, sub_eq_zero] at h2
  exact h2
end GroundTheory.ProfCoh.mappingCoconeNat
