-- Prove2me | Theorems.hex_43.hex_7a.Thm_GlobalTheory_DualOrthSum_form_blockSum
-- name    : GlobalTheory.DualOrthSum.form_blockSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:59.93858+00:00
-- url     : https://prove2.me/theorems/437ab46e-c9a7-5a71-b0bf-3369557c64f1
-- title:
--   Dual Orth Sum: form block Sum
-- statement:
--   The Dual Orth Sum construction uses the form block Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaProductOrthogonalSum.lean#L12-L16

import Mathlib
import Definitions.hex_88.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProd
import Definitions.hex_73.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaProductOrthogonalSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory NumberField
open Limits MonoidalCategory CartesianMonoidalCategory GlobalTheory.VB
open scoped ComplexOrder
open Matrix
open GlobalTheory GlobalTheory.DualOrthSum
open GlobalTheory.HermFrame

theorem GlobalTheory.DualOrthSum.form_blockSum {m n : Type} [Fintype m] [Fintype n] (A : Matrix m m ℂ)
    (B : Matrix n n ℂ) (x y : m ⊕ n → ℂ) :
    form (fromBlocks A 0 0 B) x y =
      form A (x ∘ Sum.inl) (y ∘ Sum.inl) + form B (x ∘ Sum.inr) (y ∘ Sum.inr) := by sorry
