-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_cohomologyULiftIntAddEquiv_cohomology__1319aa66bd20
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:44.955313+00:00
-- url     : https://prove2.me/submissions/9ac9428b-1d83-4098-80ac-f80fdaff1955

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge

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
open CategoryTheory Limits groupCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (z : _root_.GroundTheory.ProfCoh.cocycles A n)
    (z' : _root_.GroundTheory.ProfCoh.cocycles (uliftIntToIntRep A) n)
    (h : cochainOf (uliftIntToIntRep A) (cocycleι (uliftIntToIntRep A) n z') =
      cochainOf A (cocycleι A n z)) :
    cohomologyULiftIntAddEquiv A n (cohomologyπ A n z) = cohomologyπ (uliftIntToIntRep A) n z' := by
  set S₁ := (cochainsComplex A).sc n
  set S₂ := (cochainsComplex (uliftIntToIntRep A)).sc n
  have h₁ : S₁.moduleCatHomologyIso.hom (cohomologyπ A n z) =
      S₁.moduleCatLeftHomologyData.π (S₁.moduleCatCyclesIso.hom z) :=
    ShortComplex.π_moduleCatCyclesIso_hom_apply S₁ z
  have h₂ : S₂.moduleCatHomologyIso.hom (cohomologyπ (uliftIntToIntRep A) n z') =
      S₂.moduleCatLeftHomologyData.π (S₂.moduleCatCyclesIso.hom z') :=
    ShortComplex.π_moduleCatCyclesIso_hom_apply S₂ z'
  have hk : kerULiftIntEquiv A n (S₁.moduleCatCyclesIso.hom z) = S₂.moduleCatCyclesIso.hom z' := by
    apply Subtype.ext
    have e₁ := ShortComplex.moduleCatCyclesIso_hom_i_apply S₁ z
    have e₂ := ShortComplex.moduleCatCyclesIso_hom_i_apply S₂ z'
    change cochainsULiftIntEquiv A n (S₁.moduleCatCyclesIso.hom z).1 = (S₂.moduleCatCyclesIso.hom z').1
    apply cochainOf_injective
    change cochainOf A (S₁.moduleCatCyclesIso.hom z).1 = cochainOf (uliftIntToIntRep A) (S₂.moduleCatCyclesIso.hom z').1
    rw [show (S₁.moduleCatCyclesIso.hom z).1 = S₁.iCycles z from e₁,
      show (S₂.moduleCatCyclesIso.hom z').1 = S₂.iCycles z' from e₂]
    exact h.symm
  apply S₂.moduleCatHomologyIso.toLinearEquiv.toAddEquiv.injective
  change S₂.moduleCatHomologyIso.hom (S₂.moduleCatHomologyIso.inv
    (homologyDataULiftIntEquiv A n (S₁.moduleCatHomologyIso.hom (cohomologyπ A n z)))) = _
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply, h₁]
  change S₂.moduleCatLeftHomologyData.π (kerULiftIntEquiv A n (S₁.moduleCatCyclesIso.hom z)) = _
  rw [hk]
  exact h₂.symm
end GroundTheory.ProfCoh
