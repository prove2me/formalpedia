-- Prove2me | Theorems.hex_0b.hex_01.Thm_GlobalTheory_Mum_Desc_isPullback_baseEm_whiskerRight
-- name    : GlobalTheory.Mum.Desc.isPullback_baseEm_whiskerRight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:38:05.657587+00:00
-- url     : https://prove2.me/theorems/0b01d0f4-0cb1-56e7-972d-5b0197648ea4
-- title:
--   Desc: is Pullback base Em whisker Right
-- statement:
--   The Desc construction uses the is Pullback base Em whisker Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundlePowSectionsAlgClosureFieldBaseChange.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundlePowSectionsAlgClosureFieldBaseChange.lean#L26-L39

import Mathlib
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamExt
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundlePowSectionsAlgClosureFieldBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.Desc
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Desc
variable {R : Type} [CommRing R] [IsDomain R] (A : PolAV (Sp (FractionRing R)))

theorem GlobalTheory.Mum.Desc.isPullback_baseEm_whiskerRight {F : Type} [Field F] [Algebra (FractionRing R) F]
    (em : Kb R →ₐ[FractionRing R] F) :
    IsPullback (baseEm em ▷ A.A).left (fst (TFK (R := R) F) A.A).left (fst (TFK (R := R) (Kb R)) A.A).left
      (baseEm em).left := by sorry
