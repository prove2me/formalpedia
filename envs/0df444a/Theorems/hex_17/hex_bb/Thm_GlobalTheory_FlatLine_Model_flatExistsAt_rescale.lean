-- Prove2me | Theorems.hex_17.hex_bb.Thm_GlobalTheory_FlatLine_Model_flatExistsAt_rescale
-- name    : GlobalTheory.FlatLine.Model.flatExistsAt_rescale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:34:04.944555+00:00
-- url     : https://prove2.me/theorems/17bbca1f-05a9-55cc-91bf-949562dc36d1
-- title:
--   Model: flat Exists At rescale
-- statement:
--   The Model construction uses the flat Exists At rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotFlatExistsOfIsEmpty.lean#L202-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NotFlatExistsOfIsEmpty.lean#L202-L207

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsUnf
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotFlatExistsOfIsEmpty
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine GlobalTheory.FlatLine.Model
open NumberField IsDedekindDomain Module AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}

theorem GlobalTheory.FlatLine.Model.flatExistsAt_rescale {a : ℝ} (h : FlatExistsAt U x a) (x' : ℝ) : FlatExistsAt U x'
    (a + ((Dw.p : ℝ) - Dw.q) / 2 * (Real.log (2 * Real.pi * x') - Real.log (2 * Real.pi * x))) := by sorry
