-- Prove2me | Theorems.hex_2b.hex_1c.Thm_GlobalTheory_TensorBundle_prodCls_left
-- name    : GlobalTheory.TensorBundle.prodCls_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:55:17.889431+00:00
-- url     : https://prove2.me/theorems/2b1c255c-649d-5329-8acf-3487616b7af4
-- title:
--   Tensor Bundle: prod Cls left
-- statement:
--   The Tensor Bundle construction uses the prod Cls left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsTensorBundle.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsTensorBundle.lean#L95-L98

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_b6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTensorBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.TensorBundle
open GlobalTheory.PrimNorm GlobalTheory.MulPull GlobalTheory.Serre
variable {S : Scheme.{0}} {O : Type} [CommRing O] {G A : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A]
  [IsCommMonObj A] {L : LB G.left}
variable {I : Type} [Fintype I]
omit [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.TensorBundle.prodCls_left (f f' : I → (A ⟶ G)) {T : Over S} (x : T ⟶ A) :
    prodCls L f f' x.left = ∏ k, diff₂ (ptCls L T) (x ≫ f k) (x ≫ f' k) := by sorry
