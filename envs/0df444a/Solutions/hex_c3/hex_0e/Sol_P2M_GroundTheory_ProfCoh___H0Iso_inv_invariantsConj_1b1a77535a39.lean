-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh___H0Iso_inv_invariantsConj_1b1a77535a39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:46:46.623791+00:00
-- url     : https://prove2.me/submissions/1c385afe-d6eb-4d48-85f7-7d80b99317fd

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Theorems.hex_68.hex_13.Thm_GroundTheory_ProfCoh_cohomologyConj_H0Iso_inv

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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁]
    [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃] (hS : S.ShortExact) (g : G)
    (a : (Rep.res N.subtype S.X₃).ρ.invariants) :
    (_root_.GroundTheory.ProfCoh.δ (shortExact_map_res N hS) 0 1 rfl).hom
        ((_root_.GroundTheory.ProfCoh.H0Iso (Rep.res N.subtype S.X₃)).inv.hom (invariantsConj S.X₃ N g a)) =
      (cohomologyConj S.X₁ N 1 g).hom
        ((_root_.GroundTheory.ProfCoh.δ (shortExact_map_res N hS) 0 1 rfl).hom ((_root_.GroundTheory.ProfCoh.H0Iso (Rep.res N.subtype S.X₃)).inv.hom a)) := by
  rw [← cohomologyConj_H0Iso_inv]
  exact (congrArg (fun φ => φ.hom ((H0Iso (Rep.res N.subtype S.X₃)).inv.hom a))
    (δ_comp_cohomologyConj N hS 0 1 rfl g)).symm
end GroundTheory.ProfCoh
