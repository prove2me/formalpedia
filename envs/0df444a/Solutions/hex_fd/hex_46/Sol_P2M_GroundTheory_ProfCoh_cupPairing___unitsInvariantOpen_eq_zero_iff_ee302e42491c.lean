-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cupPairing___unitsInvariantOpen_eq_zero_iff_ee302e42491c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:20:50.034485+00:00
-- url     : https://prove2.me/submissions/88e5f293-cbc9-49f5-9641-5dba5d1e1239

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
import Theorems.hex_b9.hex_04.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cupPairing_zmodMul___f1b5b5f9fb75
import Theorems.hex_cc.hex_cb.Thm_GroundTheory_ProfCoh_exists_coboundary_iff_of_mulEquiv
import Theorems.hex_ba.hex_8f.Thm_P2M_GroundTheory_ProfCoh_res_galUnits___galFixedFieldEquivOpen_707bce3f5969
import Theorems.hex_ca.hex_78.Thm_GroundTheory_ProfCoh_charCocycle_eq_bockInt
import Theorems.hex_37.hex_89.Thm_GroundTheory_ProfCoh_exists_cocycle_cupCharClassProf
import Theorems.hex_6c.hex_dc.Thm_GroundTheory_ProfCoh_galCupClass_eq_zero_iff_of_isSepClosure
import Theorems.hex_0c.hex_6d.Thm_P2M_GroundTheory_ProfCoh_cohomology__two_eq_zero_iff_bb08cd7d7273
import Theorems.hex_37.hex_b2.Thm_P2M_GroundTheory_ProfCoh_exists_cocycle_cupPairing___bockSeq_1d457f7ed2d3
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep] {n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (hn : (n : K) ≠ 0) (U : OpenSubgroup Gal(Ksep/K))
    (z : cocycles (zmodRep.{0} (U : Subgroup Gal(Ksep/K)) n) 1)
    (a : (fixedField (U : Subgroup Gal(Ksep/K)))ˣ) :
    cupPairing (zmodMulPairing n (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep n))
        (nsmul_res_galRootsOfUnity_eq_zero hn _)) (show 1 + 1 = 2 from rfl) (cohomologyπ _ 1 z)
        ((δ (kummerSeqOpen_shortExact hn (U : Subgroup Gal(Ksep/K))) 0 1 rfl).hom
          ((H0Iso _).inv.hom (unitsInvariantOpen (U : Subgroup Gal(Ksep/K)) a))) = 0 ↔
      ∃ y : fixedField (charKer (charAdd (openChar n U z))),
        Algebra.norm (fixedField (U : Subgroup Gal(Ksep/K))) y =
          (a : fixedField (U : Subgroup Gal(Ksep/K))) := by
  have hn0 := ne_zero_of_natCast_ne_zero' hn
  have : NeZero n := ⟨hn0⟩
  rw [← galCupClass_eq_zero_iff_of_isSepClosure (openChar n U z) a,
    ← (injective_cohomologyMap_kummerSeqOpen_f_two hn U).eq_iff, map_zero,
    cohomologyMap_cupPairing_zmodMul_δ hn]
  obtain ⟨w, hw, hwc⟩ := exists_cocycle_cupPairing_δ_bockSeq hn0
    (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)) z
    (unitsInvariantOpen (U : Subgroup Gal(Ksep/K)) a)
  obtain ⟨w', hw', hwc'⟩ := exists_cocycle_cupCharClassProf
    (galUnitsZ (fixedField (U : Subgroup Gal(Ksep/K))) Ksep) (openChar n U z)
    (unitsInvariant (fixedField (U : Subgroup Gal(Ksep/K))) Ksep a)
  rw [← hw, galCupClass, ← hw', cohomologyπ_two_eq_zero_iff, cohomologyπ_two_eq_zero_iff]
  refine exists_coboundary_iff_of_mulEquiv (galFixedFieldEquivOpen U)
    (continuous_galFixedFieldEquivOpen U) (continuous_galFixedFieldEquivOpen_symm U) _ _
    (res_galUnits_ρ_galFixedFieldEquivOpen U) _ _ fun g h => ?_
  rw [hwc, hwc', charCocycle_eq_bockInt (fun σ => zmodCocycleHom z (galFixedFieldEquivOpen U σ))
    (charAdd (openChar n U z)) (fun σ => rfl)]
  rfl
end GroundTheory.ProfCoh
