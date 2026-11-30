-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.MaxIdealPoint.nsmul_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:18.398813+00:00
-- url     : https://prove2.me/submissions/d1050791-dc1c-4d8d-b56b-0ba6e2b5b791

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Theorems.hex_2e.hex_de.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_zsmul_bijective
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
open GroundTheory.Arith.Abelian.MaxIdealPoint
variable {F G H : FormalGroup 𝒪}
namespace GroundTheory.Arith.Abelian.MaxIdealPoint
theorem _root_.solution [F.IsComm] {n : ℕ} (hn : IsUnit (n : 𝒪)) :
    Function.Bijective fun x : MaxIdealPoint F => n • x := by
  have h := zsmul_bijective (F := F) (n := (n : ℤ)) (by simpa using hn)
  simpa only [natCast_zsmul] using h
end GroundTheory.Arith.Abelian.MaxIdealPoint
