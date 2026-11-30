-- Prove2me | Theorems.hex_00.hex_d1.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_eq_evalPoint
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_eq_evalPoint
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:49:50.444845+00:00
-- url     : https://prove2.me/theorems/00d10bca-bcbd-5eaa-a596-b653f32ef437
-- title:
--   Max Ideal Point: hom Apply eq eval Point
-- statement:
--   The Max Ideal Point construction uses the hom Apply eq eval Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L39-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L39-L45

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

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_eq_evalPoint (f : Hom F F) (x : MaxIdealPoint F) :
    homApply f x = evalPoint (fun _ : Unit => x) (f.apply (pointVar ())) := by sorry
