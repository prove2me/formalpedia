-- Prove2me | solution 1 for GroundTheory.Global.continuous_reciprocityMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:19:11.615979+00:00
-- url     : https://prove2.me/submissions/64eef794-49e4-49fc-aa0d-ebf63324a579

import Mathlib
import Definitions.hex_b6.hex_4a.Def_GroundTheory_GlobalFields_GlobalReciprocity_RangeDiagonalLeKerIdeleSymbol
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Theorems.hex_a8.hex_03.Thm_GroundTheory_Global_continuous_ideleSymbol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup AdeleBaseChange
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.Global
theorem _root_.solution : Continuous (reciprocityMap K L) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_ideleSymbol L)
end GroundTheory.Global
