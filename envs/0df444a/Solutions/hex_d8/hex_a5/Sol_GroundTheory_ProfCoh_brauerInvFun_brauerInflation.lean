-- Prove2me | solution 1 for GroundTheory.ProfCoh.brauerInvFun_brauerInflation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:24:31.779755+00:00
-- url     : https://prove2.me/submissions/8ab33781-6f39-48a9-94ce-4cb5fc4d2545

import Mathlib
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
import Definitions.hex_7b.hex_51.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantLevels
import Theorems.hex_56.hex_df.Thm_GroundTheory_ProfCoh_unramifiedLevelInv_eq_of_brauerInflation_eq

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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ+)
    (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2) :
    brauerInvFun F Ω ((brauerInflation (unramifiedLevel F Ω n)).hom y) =
      unramifiedLevelInv F Ω n y := by
  have hex : ∃ (m : ℕ+) (z : groupCohomology (galUnits F (unramifiedLevel F Ω m)) 2),
      (brauerInflation (unramifiedLevel F Ω m)).hom z =
        (brauerInflation (unramifiedLevel F Ω n)).hom y := ⟨n, y, rfl⟩
  rw [brauerInvFun, dif_pos hex]
  exact unramifiedLevelInv_eq_of_brauerInflation_eq F Ω hex.choose_spec.choose_spec
end GroundTheory.ProfCoh
