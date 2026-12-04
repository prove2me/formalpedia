-- Prove2me | Theorems.hex_39.hex_15.Thm_GroundTheory_ProfCoh_exists_cocycle_brauerInflation
-- name    : GroundTheory.ProfCoh.exists_cocycle_brauerInflation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:56:24.682189+00:00
-- url     : https://prove2.me/theorems/3915b2d1-d5f0-519f-91be-6951b425f602
-- title:
--   Prof Coh: exists cocycle brauer Inflation
-- statement:
--   The Prof Coh construction uses the exists cocycle brauer Inflation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L178-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolUnramified.lean#L178-L194

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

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
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel Ω]
  [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

theorem GroundTheory.ProfCoh.exists_cocycle_brauerInflation (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (c : cocycles₂ (galUnits.{0} F E)) :
    ∃ z : cocycles (galUnits.{0} F Ω) 2,
      (brauerInflation E).hom ((H2π _).hom c) = cohomologyπ _ 2 z ∧
      ∀ v : Fin 2 → Gal(Ω/F), cochainOf _ (cocycleι _ 2 z) v =
        (unitsRestrictHom E).hom (c (AlgEquiv.restrictNormalHom E (v 0),
          AlgEquiv.restrictNormalHom E (v 1))) := by sorry
