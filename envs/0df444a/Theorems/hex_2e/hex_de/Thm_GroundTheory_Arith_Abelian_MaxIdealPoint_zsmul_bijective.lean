-- Prove2me | Theorems.hex_2e.hex_de.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_zsmul_bijective
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.zsmul_bijective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:49:50.429235+00:00
-- url     : https://prove2.me/theorems/2edebad3-52c0-53d9-93bc-650ce68869e9
-- title:
--   Max Ideal Point: zsmul bijective
-- statement:
--   The Max Ideal Point construction uses the zsmul bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L58-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L58-L69

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
open GroundTheory.Arith.Abelian.MaxIdealPoint
variable {F G H : FormalGroup 𝒪}

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.zsmul_bijective [F.IsComm] {n : ℤ} (hn : IsUnit (n : 𝒪)) :
    Function.Bijective fun x : MaxIdealPoint F => n • x := by sorry
