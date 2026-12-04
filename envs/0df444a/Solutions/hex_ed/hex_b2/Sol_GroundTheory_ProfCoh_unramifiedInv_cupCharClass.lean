-- Prove2me | solution 1 for GroundTheory.ProfCoh.unramifiedInv_cupCharClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:54:00.592976+00:00
-- url     : https://prove2.me/submissions/c17816f1-1e6a-4c34-bd48-08026a276893

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Theorems.hex_a7.hex_ac.Thm_GroundTheory_ProfCoh_h2IntAddEquiv_charClass
import Theorems.hex_81.hex_47.Thm_GroundTheory_ProfCoh_unramifiedInv_apply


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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsUnramified K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (χ : Additive Gal(L/K) →+ AddCircle (1 : ℚ))
    (a : (galUnitsZ K L).ρ.invariants) :
    unramifiedInv K L ((cupCharClass (galUnitsZ K L) χ).hom a) =
      QZ.toAddCircle.symm (ord ((Additive.toMul (a : Additive Lˣ) : Lˣ) : L) •
        χ (Additive.ofMul (frob K L))) := by
  rw [unramifiedInv_apply, cupCharClass_apply_charCocycle]
  have hv : (h2Valuation K L).hom ((H2π (galUnitsZ K L)).hom ⟨fun p => charCocycle χ p • (a : galUnitsZ K L),
      smul_mem_cocycles₂ ⟨charCocycle χ, charCocycle_mem χ⟩ a⟩) =
      ord ((Additive.toMul (a : Additive Lˣ) : Lˣ) : L) • charClass χ := by
    rw [charClass_eq_H2π, ← map_zsmul, h2Valuation]
    erw [groupCohomology.H2π_comp_map_apply]
    congr 1
    refine Subtype.ext (funext fun p => ?_)
    change (unitsValuation K L).hom (charCocycle χ p • (a : galUnitsZ K L)) =
      ord ((Additive.toMul (a : Additive Lˣ) : Lˣ) : L) • charCocycle χ p
    rw [map_zsmul, unitsValuation_hom_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hv, map_zsmul, h2IntAddEquiv_charClass]
  rfl
end GroundTheory.ProfCoh
