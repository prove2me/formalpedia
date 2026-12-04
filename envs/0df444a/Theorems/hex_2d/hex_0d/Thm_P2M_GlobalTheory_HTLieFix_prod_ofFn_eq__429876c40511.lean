-- Prove2me | Theorems.hex_2d.hex_0d.Thm_P2M_GlobalTheory_HTLieFix_prod_ofFn_eq__429876c40511
-- name    : P2M_GlobalTheory_HTLieFix_prod_ofFn_eq__429876c40511
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:45:29.358774+00:00
-- url     : https://prove2.me/theorems/2d0d4b71-0dc7-58ee-8915-2d098e71828c
-- title:
--   P2 M Global Theory HTLie Fix prod of Fn eq  429876c40511: P2 M Global Theory HTLie Fix prod of Fn eq  429876c40511
-- statement:
--   The P2 M Global Theory HTLie Fix prod of Fn eq  429876c40511 construction uses the P2 M Global Theory HTLie Fix prod of Fn eq  429876c40511 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFixLine.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentFixLine.lean#L31-L36

import Mathlib
import Definitions.hex_13.hex_12.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainFibFinite
import Definitions.hex_b3.hex_69.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_ChainOfKernelsUnique
import Definitions.hex_28.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentCoordsBaseChangeSmoothCommGroupStatement
import Definitions.hex_1a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieMultIffFinrankCommonEigenspaceCoords
import Definitions.hex_cd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentFixLine
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.IwLevel
open GlobalTheory GlobalTheory.HTLieFix

theorem P2M_GlobalTheory_HTLieFix_prod_ofFn_eq__429876c40511 {G : Type} [Monoid G] {V : Type} [AddCommMonoid V] (T : V → G)
    (h0 : T 0 = 1) (hadd : ∀ c c', T (c + c') = T c * T c') :
    ∀ {a : ℕ} (w : Fin a → V), (List.ofFn (fun i => T (w i))).prod = T (∑ i, w i)
  := by sorry

alias «GlobalTheory».«HTLieFix».«prod_ofFn_eq'» := P2M_GlobalTheory_HTLieFix_prod_ofFn_eq__429876c40511
