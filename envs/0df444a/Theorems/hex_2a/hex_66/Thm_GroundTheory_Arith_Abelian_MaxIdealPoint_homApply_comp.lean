-- Prove2me | Theorems.hex_2a.hex_66.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_homApply_comp
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:50:32.069325+00:00
-- url     : https://prove2.me/theorems/2a6632a2-eecd-4f1c-9f6e-5f54ab5ee857
-- title:
--   Max Ideal Point: hom Apply comp
-- statement:
--   The Max Ideal Point construction uses the hom Apply comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L27-L32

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

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.homApply_comp (g : Hom G H) (f : Hom F G) (x : MaxIdealPoint F) :
    homApply (g.comp f) x = homApply g (homApply f x) := by sorry
