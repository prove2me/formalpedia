-- Prove2me | Theorems.hex_0a.hex_13.Thm_GlobalTheory_Mum_Two_HomConst_exists_torus_hom
-- name    : GlobalTheory.Mum.Two.HomConst.exists_torus_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:38:44.408663+00:00
-- url     : https://prove2.me/theorems/0a13dbb0-3211-59a2-b5b3-70644a903f3a
-- title:
--   Hom Const: exists torus hom
-- statement:
--   The Hom Const construction uses the exists torus hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupHomCharacterMapConstant.lean#L101-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupHomCharacterMapConstant.lean#L101-L129

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_c1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismCharacterMapConstant
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupHomCharacterMapConstant
import Theorems.hex_c3.hex_d5.Thm_GlobalTheory_GenScheme_exists_torus_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.HomConst
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ : DegPre R} {e : ℕ}
  {G₁ G₂ : Over (Sp R)} [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]

theorem GlobalTheory.Mum.Two.HomConst.exists_torus_hom (hR : AdmBase R I) (g₁ : GtCoord I D₁ e G₁) (g₂ : GtCoord I D₂ e G₂)
    (a : thickObj R I e G₁ ⟶ thickObj R I e G₂) [IsMonHom a] :
    ∃ h : D₂.X →+ D₁.X, ∃ t, TorusHomOf h t ∧ g₁.i ≫ a = t ≫ g₂.i := by sorry
