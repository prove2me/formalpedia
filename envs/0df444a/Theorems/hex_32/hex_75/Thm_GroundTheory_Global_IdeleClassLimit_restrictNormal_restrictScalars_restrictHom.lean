-- Prove2me | Theorems.hex_32.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_restrictNormal_restrictScalars_restrictHom
-- name    : GroundTheory.Global.IdeleClassLimit.restrictNormal_restrictScalars_restrictHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:55:01.693701+00:00
-- url     : https://prove2.me/theorems/3275d383-117a-513c-bbcc-146a49f3b1fb
-- title:
--   Idele Class Limit: restrict Normal restrict Scalars restrict Hom
-- statement:
--   The Idele Class Limit construction uses the restrict Normal restrict Scalars restrict Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L160-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L160-L169

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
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
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger

theorem GroundTheory.Global.IdeleClassLimit.restrictNormal_restrictScalars_restrictHom {F E F' E' : FiniteSubfield} [Fact (F ≤ E)]
    [Fact (F' ≤ E')] [hFF' : Fact (F ≤ F')] [Fact (E ≤ E')] [Fact (F ≤ E')]
    [(E.1.fixingSubgroup.subgroupOf F.1.fixingSubgroup).Normal]
    [(E'.1.fixingSubgroup.subgroupOf F'.1.fixingSubgroup).Normal] (g : F'.1.fixingSubgroup) :
    ((restrictHom (E := E') g).restrictScalars F.1).restrictNormal E.1 =
      restrictHom (E := E) (⟨g, IntermediateField.fixingSubgroup_le
        (show F.1 ≤ F'.1 from hFF'.out) g.2⟩ : F.1.fixingSubgroup) := by sorry
