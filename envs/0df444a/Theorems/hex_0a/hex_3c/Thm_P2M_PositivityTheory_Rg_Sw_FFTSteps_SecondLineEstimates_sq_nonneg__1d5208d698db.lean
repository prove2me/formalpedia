-- Prove2me | Theorems.hex_0a.hex_3c.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
-- name    : P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:31:16.174078+00:00
-- url     : https://prove2.me/theorems/0a3ca3d0-6948-42b8-93a1-808b570666fa
-- title:
--   P2 M Positivity Theory Rg Sw FFTSteps Second Line Estimates sq nonneg  1d5208d698db: P2 M Positivity Theory Rg Sw FFTSteps Second Line Estimates sq nonneg  1d5208d698db
-- statement:
--   The P2 M Positivity Theory Rg Sw FFTSteps Second Line Estimates sq nonneg  1d5208d698db construction uses the P2 M Positivity Theory Rg Sw FFTSteps Second Line Estimates sq nonneg  1d5208d698db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLineA.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/SecLineA.lean#L17-L18

import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_9c.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_OneAddPowMulExpLe
import Definitions.hex_c9.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_SecLineA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates
variable {m n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db (x : Fin m → Fin n → ℂ) : 0 ≤ _root_.PositivityTheory.Rg.Sw.FFTSteps.SecondLineEstimates.sq x := by sorry

alias «PositivityTheory».«Rg».«Sw».«FFTSteps».«SecondLineEstimates».«sq_nonneg'» := P2M_PositivityTheory_Rg_Sw_FFTSteps_SecondLineEstimates_sq_nonneg__1d5208d698db
