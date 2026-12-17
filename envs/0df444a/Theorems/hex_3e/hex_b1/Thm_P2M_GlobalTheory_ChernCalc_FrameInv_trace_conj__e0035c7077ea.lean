-- Prove2me | Theorems.hex_3e.hex_b1.Thm_P2M_GlobalTheory_ChernCalc_FrameInv_trace_conj__e0035c7077ea
-- name    : P2M_GlobalTheory_ChernCalc_FrameInv_trace_conj__e0035c7077ea
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:57:45.109242+00:00
-- url     : https://prove2.me/theorems/3eb10f68-33e1-519d-90fa-46ea9e10d3c6
-- title:
--   P2 M Global Theory Chern Calc Frame Inv trace conj  e0035c7077ea: P2 M Global Theory Chern Calc Frame Inv trace conj  e0035c7077ea
-- statement:
--   The P2 M Global Theory Chern Calc Frame Inv trace conj  e0035c7077ea construction uses the P2 M Global Theory Chern Calc Frame Inv trace conj  e0035c7077ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTransgressionFormsFrameInvariant.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernTransgressionFormsFrameInvariant.lean#L30-L31

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MdbarZeroOfHolo
import Definitions.hex_f0.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTransgressionFormsFrameInvariant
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
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.FrameInv
variable {r R : Type} [Fintype r] [DecidableEq r] [CommRing R] {P Q : Matrix r r R}

theorem P2M_GlobalTheory_ChernCalc_FrameInv_trace_conj__e0035c7077ea (h : Q * P = 1) (A : Matrix r r R) : (P * A * Q).trace = A.trace := by sorry

alias «GlobalTheory».«ChernCalc».«FrameInv».«trace_conj'» := P2M_GlobalTheory_ChernCalc_FrameInv_trace_conj__e0035c7077ea
