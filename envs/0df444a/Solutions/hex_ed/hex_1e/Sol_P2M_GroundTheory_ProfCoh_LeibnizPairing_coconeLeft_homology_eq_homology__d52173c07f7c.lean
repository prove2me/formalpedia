-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_LeibnizPairing_coconeLeft_homology_eq_homology__d52173c07f7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:16:20.218826+00:00
-- url     : https://prove2.me/submissions/cd56724e-2a67-43c9-919e-33375359cbaa

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_55.hex_3b.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseCupCone
import Theorems.hex_7f.hex_0f.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_d_hom_apply__4714cead730a
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_82.hex_99.Thm_P2M_GroundTheory_ProfCoh_mappingCoconeNat_exists_homology__homology__e35043b75ba0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k : Type u} [CommRing k] {K L K' L' N N' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L}
  {f' : K' ⟶ L'} (μL : LeibnizPairing L N' L') (ρ : N ⟶ N') (μK : LeibnizPairing K N K')
  (hc : ∀ {r s n : ℕ} (h : r + s = n) (x : K.X r) (z : N.X s),
    (f'.f n).hom (μK.μ h x z) = μL.μ h ((f.f r).hom x) ((ρ.f s).hom z))
namespace GroundTheory.ProfCoh
namespace LeibnizPairing
theorem _root_.solution {p s m : ℕ} (h : p + 1 + s = m + 1)
    (X : (mappingCoconeNat f).cycles (p + 1)) (e : N.cycles s) (q : K'.X m) (w : L'.cycles m)
    (hq : (K'.d m (m + 1)).hom q = μK.μ h (((mappingCoconeNat f).iCycles (p + 1)).hom X).1 ((N.iCycles s).hom e))
    (hw : (L'.iCycles m).hom w =
      μL.μ (show p + s = m by omega) (show L.X p from (((mappingCoconeNat f).iCycles (p + 1)).hom X).2)
        ((ρ.f s).hom ((N.iCycles s).hom e)) - (f'.f m).hom q) :
    (LeibnizPairing.coconeLeft μL ρ μK hc).homology h (((mappingCoconeNat f).homologyπ (p + 1)).hom X)
        ((N.homologyπ s).hom e) =
      (mappingCoconeNat.homologyδ f' m).hom ((L'.homologyπ m).hom w) := by
  rw [LeibnizPairing.homology_homologyπ]
  obtain ⟨c', hc'1, hc'2⟩ := mappingCoconeNat.exists_homologyδ_homologyπ f' m w
  rw [hc'1]
  have key : (LeibnizPairing.coconeLeft μL ρ μK hc).cycles h X e =
      c' + ((mappingCoconeNat f').toCycles m (m + 1)).hom ((q, 0) : K'.X m × shiftNegOneX L' m) := by
    apply iCycles_hom_injective
    have e1 := LeibnizPairing.iCycles_cycles (LeibnizPairing.coconeLeft μL ρ μK hc) h X e
    have e2 := iCycles_toCycles_hom_apply (mappingCoconeNat f') m (m + 1)
      ((q, 0) : K'.X m × shiftNegOneX L' m)
    rw [map_add, e1, e2, mappingCoconeNat_d_hom_apply']
    refine Prod.ext ?_ ?_
    · change μK.μ h (((mappingCoconeNat f).iCycles (p + 1)).hom X).1 ((N.iCycles s).hom e) =
        (((mappingCoconeNat f').iCycles (m + 1)).hom c').1 + (K'.d m (m + 1)).hom q
      rw [show (((mappingCoconeNat f').iCycles (m + 1)).hom c').1 = 0 from congrArg Prod.fst hc'2, zero_add, hq]
    · change μL.μ (show p + s = m by omega) (show L.X p from (((mappingCoconeNat f).iCycles (p + 1)).hom X).2)
          ((ρ.f s).hom ((N.iCycles s).hom e)) =
        (((mappingCoconeNat f').iCycles (m + 1)).hom c').2 +
          (shiftNegOneSucc L' m ((f'.f m).hom q) + (shiftNegOneD L' m).hom 0)
      rw [show (((mappingCoconeNat f').iCycles (m + 1)).hom c').2 =
          shiftNegOneSucc L' m ((L'.iCycles m).hom w) from congrArg Prod.snd hc'2, map_zero, add_zero,
        shiftNegOneSucc_apply, shiftNegOneSucc_apply, hw]
      exact (sub_add_cancel _ _).symm
  rw [key, map_add]
  exact (congrArg (_ + ·) (homologyπ_toCycles_hom_apply (mappingCoconeNat f') m (m + 1)
    ((q, 0) : K'.X m × shiftNegOneX L' m))).trans (add_zero _)
end LeibnizPairing
end GroundTheory.ProfCoh
