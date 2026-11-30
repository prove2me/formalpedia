-- Prove2me | solution 1 for GlobalTheory.LocM.Lift.exists_valuationSubring_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:21:17.311945+00:00
-- url     : https://prove2.me/submissions/9db4e2ea-f647-485f-90fa-2388165f043c

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocToFracAlgebraMap
import Definitions.hex_0f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsValuationSubringCentre
import Theorems.hex_d7.hex_4f.Thm_GlobalTheory_LocM_Lift_locToFrac_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Lift
namespace GlobalTheory.LocM.Lift
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] (P : Ideal R)
    [P.IsPrime] :
    ∃ (V : ValuationSubring (FractionRing R)) (ι : R →+* V),
      V.subtype.comp ι = algebraMap R (FractionRing R) ∧
      (∀ r ∈ P, ι r ∈ IsLocalRing.maximalIdeal V) ∧ ∀ r ∉ P, IsUnit (ι r) := by
  obtain ⟨V, hle⟩ := (LocalSubring.range (locToFrac P)).exists_le_valuationSubring
  obtain ⟨h1, h2⟩ := hle
  have hV : ∀ x, locToFrac P x ∈ V := fun x => h1 ⟨x, rfl⟩
  let g : Localization.AtPrime P →+* V := (locToFrac P).codRestrict V hV
  have hg : IsLocalHom g := by
    refine ⟨fun x hx => ?_⟩
    have hr : IsLocalHom (locToFrac P).rangeRestrict :=
      .of_surjective _ (locToFrac P).rangeRestrict_surjective
    refine hr.1 x (h2.1 ⟨locToFrac P x, x, rfl⟩ ?_)
    obtain ⟨⟨y, hy⟩, e⟩ := isUnit_iff_exists_inv.mp hx
    exact isUnit_iff_exists_inv.mpr ⟨⟨y, hy⟩, Subtype.ext congr(($e).1)⟩
  refine ⟨V, g.comp (algebraMap R (Localization.AtPrime P)), ?_, fun r hr => ?_, fun r hr => ?_⟩
  · ext r
    exact locToFrac_algebraMap P r
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := (isUnit_map_iff g _).mp hu
    have hm : algebraMap R (Localization.AtPrime P) r ∈ IsLocalRing.maximalIdeal _ := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ hr
    exact hm this
  · exact (IsLocalization.map_units (Localization.AtPrime P) (⟨r, hr⟩ : P.primeCompl)).map g
end GlobalTheory.LocM.Lift
