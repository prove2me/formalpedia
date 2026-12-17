-- Prove2me | Theorems.hex_39.hex_8d.Thm_GlobalTheory_ChernReal_chernAt_isType_isReal
-- name    : GlobalTheory.ChernReal.chernAt_isType_isReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:18:43.771123+00:00
-- url     : https://prove2.me/theorems/398d6571-c2c5-571b-8413-ee0d56b70c03
-- title:
--   Chern Real: chern At is Type is Real
-- statement:
--   The Chern Real construction uses the chern At is Type is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernRealClosed.lean#L193-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernRealClosed.lean#L193-L203

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernRealClosed
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory GlobalTheory.ChernReal
open Matrix Filter Topology MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ComplexConjugate ComplexOrder
variable {n : ℕ}
variable {r : Type} [Fintype r] [DecidableEq r]

theorem GlobalTheory.ChernReal.chernAt_isType_isReal {H : V n → Matrix r r ℂ} {v : V n} (h : MContDiffAt 2 H v)
    (hh : ∀ᶠ x in 𝓝 v, (H x).IsHermitian) (hu : IsUnit (H v).det) (j : ℕ) :
    IsType j j (chernAt H v j : Alt n) ∧ IsReal (chernAt H v j : Alt n) := by sorry
