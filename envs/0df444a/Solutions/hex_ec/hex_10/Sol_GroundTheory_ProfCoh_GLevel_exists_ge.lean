-- Prove2me | solution 1 for GroundTheory.ProfCoh.GLevel.exists_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:14:06.183499+00:00
-- url     : https://prove2.me/submissions/4816500d-3ebe-4b5c-ba05-2da8178c1fba

import Mathlib
import Definitions.hex_19.hex_1a.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Invariants
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_3e.hex_91.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable (K : FiniteSubfield)
open GroundTheory.ProfCoh.GLevel
variable {K}
namespace GroundTheory.ProfCoh.GLevel
theorem _root_.solution (p q : GLevel K) : ∃ r : GLevel K, p ≤ r ∧ q ≤ r := by
  let S : FiniteSubfield := ⟨p.1.1 ⊔ q.1.1, inferInstance⟩
  refine ⟨⟨galoisClosure S, p.2.1.trans ((show p.1.1 ≤ p.1.1 ⊔ q.1.1 from le_sup_left).trans
    (le_galoisClosure S)), normal_fixingSubgroup_galoisClosure S⟩, ?_, ?_⟩
  · exact (show p.1.1 ≤ p.1.1 ⊔ q.1.1 from le_sup_left).trans (le_galoisClosure S)
  · exact (show q.1.1 ≤ p.1.1 ⊔ q.1.1 from le_sup_right).trans (le_galoisClosure S)
end GroundTheory.ProfCoh.GLevel
