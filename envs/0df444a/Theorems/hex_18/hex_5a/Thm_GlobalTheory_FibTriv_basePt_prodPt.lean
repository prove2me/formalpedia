-- Prove2me | Theorems.hex_18.hex_5a.Thm_GlobalTheory_FibTriv_basePt_prodPt
-- name    : GlobalTheory.FibTriv.basePt_prodPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:20:53.814483+00:00
-- url     : https://prove2.me/theorems/185a6fc7-f92a-5a3a-ab5d-1fe1a88b8cab
-- title:
--   Fib Triv: base Pt prod Pt
-- statement:
--   The Fib Triv construction uses the base Pt prod Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableProdPt.lean#L26-L27

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableProdPt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.LineForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.FibTriv

theorem GlobalTheory.FibTriv.basePt_prodPt {d : ℕ} (z : V d) (x : ℂ) : basePt (prodPt z x) = z := by sorry
