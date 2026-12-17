-- Prove2me | Theorems.hex_20.hex_4d.Thm_GlobalTheory_Mean4O_HtComb_finsum_rel
-- name    : GlobalTheory.Mean4O.HtComb.finsum_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:28:19.537725+00:00
-- url     : https://prove2.me/theorems/204dffe9-dc6e-55c3-a4d6-07a6bc92cd8d
-- title:
--   Ht Comb: finsum rel
-- statement:
--   The Ht Comb construction uses the finsum rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDecompositionClosedPoint.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightDecompositionClosedPoint.lean#L16-L23

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f8.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HtTrivAndNefIff
import Definitions.hex_87.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightDecompositionClosedPoint
import Theorems.hex_d1.hex_58.Thm_GlobalTheory_UU_finsum_rel
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.HtComb

theorem GlobalTheory.Mean4O.HtComb.finsum_rel {α ι : Type} [Fintype ι] {p : α → Prop} (hp : {y | p y}.Finite) (a l d : α → ℝ) (c : ι → α → ℝ)
    (q r : ℝ) (b : ι → ℝ) (h : ∀ y, p y → q * a y = l y + ∑ i, b i * c i y - r * d y) :
    q * ∑ᶠ (y) (_ : p y), a y =
      (∑ᶠ (y) (_ : p y), l y) + ∑ i, b i * (∑ᶠ (y) (_ : p y), c i y) - r * ∑ᶠ (y) (_ : p y), d y := by sorry
