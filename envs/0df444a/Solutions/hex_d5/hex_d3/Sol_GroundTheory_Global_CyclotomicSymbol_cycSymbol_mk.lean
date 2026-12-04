-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.cycSymbol_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:15:58.257217+00:00
-- url     : https://prove2.me/submissions/2c8a4496-3cac-4561-9fe7-b3d73fb62bb3

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (x : IdeleGroup K.1) :
    cycSymbol K (IdeleClassGroup.mk K.1 x) =
      reciprocityMap (IdeleClassGroup.mk ℚ (ideleNorm ℚ K.1 x)) := by
  rw [cycSymbol, MonoidHom.comp_apply, ideleClassNorm_mk]
end GroundTheory.Global.CyclotomicSymbol
