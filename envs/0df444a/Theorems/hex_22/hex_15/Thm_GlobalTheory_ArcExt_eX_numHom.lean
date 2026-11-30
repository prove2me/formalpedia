-- Prove2me | Theorems.hex_22.hex_15.Thm_GlobalTheory_ArcExt_eX_numHom
-- name    : GlobalTheory.ArcExt.eX_numHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:48:43.30987+00:00
-- url     : https://prove2.me/theorems/2215d712-7ad1-4b20-85c4-1a9b5cfd322f
-- title:
--   Arc Ext: e X num Hom
-- statement:
--   The Arc Ext construction uses the e X num Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGtExtOfTorsion.lean#L217-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGtExtOfTorsion.lean#L217-L217

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_40.hex_73.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionOverZero
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ArcExt
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : f.comp (algebraMap (FractionRing R) F) = algebraMap (FractionRing R) F')
variable (hB : D.TauBimult) {k : ℕ}
variable {N : NumD F} {N' : NumD F'} (ν : NumOf D F N) (ν' : NumOf D F' N')
  (hJ : ∀ ψ, ν'.J (spMap f ≫ ψ) = ν.J ψ) (hth : ν'.th = ν.th)

theorem GlobalTheory.ArcExt.eX_numHom (y : N.X) : ν'.eX ((numHom f hf ν ν' hJ hth).e y) = ν.eX y := by sorry
