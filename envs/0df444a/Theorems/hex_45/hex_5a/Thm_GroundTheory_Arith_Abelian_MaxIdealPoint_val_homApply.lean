-- Prove2me | Theorems.hex_45.hex_5a.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_val_homApply
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.val_homApply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:50.438233+00:00
-- url     : https://prove2.me/theorems/455a43e4-2fd4-5d98-8a6a-1e03a024b912
-- title:
--   Max Ideal Point: val hom Apply
-- statement:
--   The Max Ideal Point construction uses the val hom Apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L23-L25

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

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.val_homApply (f : Hom F G) (x : MaxIdealPoint F) :
    (homApply f x).val = psEvalAt (f.toPowerSeries : MvPowerSeries Unit 𝒪) fun _ => x.val := by sorry
