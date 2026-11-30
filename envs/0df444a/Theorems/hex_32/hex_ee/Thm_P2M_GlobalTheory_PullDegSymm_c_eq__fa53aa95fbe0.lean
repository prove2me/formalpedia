-- Prove2me | Theorems.hex_32.hex_ee.Thm_P2M_GlobalTheory_PullDegSymm_c_eq__fa53aa95fbe0
-- name    : P2M_GlobalTheory_PullDegSymm_c_eq__fa53aa95fbe0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:33:35.389409+00:00
-- url     : https://prove2.me/theorems/32eed068-4ea9-5926-af3f-8422586b7997
-- title:
--   P2 M Global Theory Pull Deg Symm c eq  fa53aa95fbe0: P2 M Global Theory Pull Deg Symm c eq  fa53aa95fbe0
-- statement:
--   The P2 M Global Theory Pull Deg Symm c eq  fa53aa95fbe0 construction uses the P2 M Global Theory Pull Deg Symm c eq  fa53aa95fbe0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CarriesAtRev.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CarriesAtRev.lean#L127-L131

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification (CarriesAt PullIdent)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PullDegSymm
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R}

theorem P2M_GlobalTheory_PullDegSymm_c_eq__fa53aa95fbe0 (p : PullIdent (RingHom.id R) D D') (χ : D.X) :
    (D.c χ).left ≫ Finv p = GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification.specOf (RingHom.id R) ≫ (D'.c (p.xe.symm χ)).left := by sorry

alias «GlobalTheory».«PullDegSymm».«c_eq'» := P2M_GlobalTheory_PullDegSymm_c_eq__fa53aa95fbe0
