-- Prove2me | solution 1 for GroundTheory.ProfCoh.CyclotomicLayer.cyclotomicLayer_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:25.740439+00:00
-- url     : https://prove2.me/submissions/5a5029f3-94c4-49e8-b78b-8b9970daa12f

import Mathlib
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_56.hex_35.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegrees_Layers
import Theorems.hex_72.hex_0d.Thm_GroundTheory_ProfCoh_CyclotomicLayer_zhatLayerField_le_zhatField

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
open NumberField IntermediateField GroundTheory.Global GroundTheory.Global.Cyclotomic FiniteSubfield GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.ProfCoh.CyclotomicLayer
variable (K : FiniteSubfield) (r : ℕ+)
namespace GroundTheory.ProfCoh.CyclotomicLayer
theorem _root_.solution : (cyclotomicLayer K r).1 ≤ K.1 ⊔ zhatField :=
  sup_le_sup_left (zhatLayerField_le_zhatField r) K.1
end GroundTheory.ProfCoh.CyclotomicLayer
