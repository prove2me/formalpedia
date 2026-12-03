-- Prove2me | solution 1 for GroundTheory.ProfCoh.mappingCoconeNat.homotopy_apply_zero_of_d_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:57:40.108508+00:00
-- url     : https://prove2.me/submissions/d9ddfb82-2e4b-4dfc-b841-5b8476930142

import Mathlib
import Definitions.hex_1d.hex_72.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConePairing
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {KA LA KC LC N LN KA' LA' KC' LC' N' LN' : CochainComplex (ModuleCat.{u} k) ℕ}
  {fA : KA ⟶ LA} {fC : KC ⟶ LC} {ρ : N ⟶ LN}
  {fA' : KA' ⟶ LA'} {fC' : KC' ⟶ LC'} {ρ' : N' ⟶ LN'}
  {αA : KA ⟶ KA'} {βA : LA ⟶ LA'} {αC : KC ⟶ KC'} {βC : LC ⟶ LC'} {αN : N ⟶ N'}
  {βN : LN ⟶ LN'}
  (hA : Homotopy (fA ≫ βA) (αA ≫ fA')) (hC : Homotopy (fC ≫ βC) (αC ≫ fC'))
  (hN : Homotopy (ρ ≫ βN) (αN ≫ ρ'))
  (μL : LeibnizPairing LA LN LC) (μK : LeibnizPairing KA N KC)
  (μL' : LeibnizPairing LA' LN' LC') (μK' : LeibnizPairing KA' N' KC')
include hN
namespace GroundTheory.ProfCoh.mappingCoconeNat
theorem _root_.solution (z : N.X 0) (hz : (N.d 0 1).hom z = 0) :
    (βN.f 0).hom ((ρ.f 0).hom z) = (ρ'.f 0).hom ((αN.f 0).hom z) := by
  have e := congrArg (fun φ => φ.hom z) (hN.comm 0)
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_add, LinearMap.add_apply] at e
  rw [Homotopy.dNext_cochainComplex, Homotopy.prevD_zero_cochainComplex] at e
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero, ModuleCat.hom_zero,
    LinearMap.zero_apply, zero_add] at e
  exact e
end GroundTheory.ProfCoh.mappingCoconeNat
