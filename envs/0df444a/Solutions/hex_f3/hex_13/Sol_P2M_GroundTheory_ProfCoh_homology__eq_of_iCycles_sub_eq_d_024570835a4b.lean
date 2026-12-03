-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_homology__eq_of_iCycles_sub_eq_d_024570835a4b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:57:45.832121+00:00
-- url     : https://prove2.me/submissions/20a11bf3-6d1c-480f-8cd2-473367f58843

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
variable {KA LA KC LC N LN KA' LA' KC' LC' N' LN' : CochainComplex (ModuleCat.{u} k) ℕ}
  {fA : KA ⟶ LA} {fC : KC ⟶ LC} {ρ : N ⟶ LN}
  {fA' : KA' ⟶ LA'} {fC' : KC' ⟶ LC'} {ρ' : N' ⟶ LN'}
  {αA : KA ⟶ KA'} {βA : LA ⟶ LA'} {αC : KC ⟶ KC'} {βC : LC ⟶ LC'} {αN : N ⟶ N'}
  {βN : LN ⟶ LN'}
  (hA : Homotopy (fA ≫ βA) (αA ≫ fA')) (hC : Homotopy (fC ≫ βC) (αC ≫ fC'))
  (hN : Homotopy (ρ ≫ βN) (αN ≫ ρ'))
  (μL : LeibnizPairing LA LN LC) (μK : LeibnizPairing KA N KC)
  (μL' : LeibnizPairing LA' LN' LC') (μK' : LeibnizPairing KA' N' KC')
namespace GroundTheory.ProfCoh.mappingCoconeNat
namespace _root_.GroundTheory.ProfCoh
theorem _root_.solution (P : CochainComplex (ModuleCat.{u} k) ℕ)
    {m : ℕ} (a b : P.cycles (m + 1)) (c : P.X m)
    (h : (P.iCycles (m + 1)).hom a - (P.iCycles (m + 1)).hom b = (P.d m (m + 1)).hom c) :
    (P.homologyπ (m + 1)).hom a = (P.homologyπ (m + 1)).hom b := by
  have e : a - b = (P.toCycles m (m + 1)).hom c :=
    iCycles_hom_injective P (m + 1) (by rw [map_sub, h, iCycles_toCycles_hom_apply])
  rw [← sub_eq_zero, ← map_sub, e, homologyπ_toCycles_hom_apply]
end _root_.GroundTheory.ProfCoh
end GroundTheory.ProfCoh.mappingCoconeNat
