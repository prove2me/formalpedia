-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.val_norm_fixedEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:28:50.732496+00:00
-- url     : https://prove2.me/submissions/052c7e3c-6416-401c-adb0-3da53376759d

import Mathlib
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers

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
open NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (K : FiniteSubfield) (a : IdeleClassGroup K.1) :
    val (norm IdeleClassLimit ⊤ K.1.fixingSubgroup (fixedEquiv K a)) = cycDegree (cycSymbol K a) := by
  have h := val_norm_of (U := K.1.fixingSubgroup) rfl a (fixedEquiv K a).2
  convert h using 3
  exact Subtype.ext (coe_fixedEquiv K a)
end GroundTheory.Global.IdeleClassLimit
