-- Prove2me | Theorems.hex_14.hex_73.Thm_GroundTheory_ProfCoh_mappingCoconeNat_f_fst_eq_zero_of_d_eq_zero
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.f_fst_eq_zero_of_d_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:48.519668+00:00
-- url     : https://prove2.me/theorems/14731bb1-5814-5332-b33b-a3881c61370f
-- title:
--   mapping Cocone Nat: f fst eq zero of d eq zero
-- statement:
--   The mapping Cocone Nat construction uses the f fst eq zero of d eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/ConeProduct.lean#L31-L37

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

theorem GroundTheory.ProfCoh.mappingCoconeNat.f_fst_eq_zero_of_d_eq_zero (p : (mappingCoconeNat f).X 0)
    (hp : ((mappingCoconeNat f).d 0 1).hom p = 0) :
    (f.f 0).hom p.1 = 0 := by sorry
