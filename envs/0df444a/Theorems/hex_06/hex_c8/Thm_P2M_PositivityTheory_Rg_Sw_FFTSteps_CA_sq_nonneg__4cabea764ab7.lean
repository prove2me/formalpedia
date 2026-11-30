-- Prove2me | Theorems.hex_06.hex_c8.Thm_P2M_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_nonneg__4cabea764ab7
-- name    : P2M_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_nonneg__4cabea764ab7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:20:41.06505+00:00
-- url     : https://prove2.me/theorems/06c89c6c-818d-5e5e-a8d7-07067252aec4
-- title:
--   P2 M Positivity Theory Rg Sw FFTSteps CA sq nonneg  4cabea764ab7: P2 M Positivity Theory Rg Sw FFTSteps CA sq nonneg  4cabea764ab7
-- statement:
--   The P2 M Positivity Theory Rg Sw FFTSteps CA sq nonneg  4cabea764ab7 construction uses the P2 M Positivity Theory Rg Sw FFTSteps CA sq nonneg  4cabea764ab7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L143-L144

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}

theorem P2M_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_nonneg__4cabea764ab7 (x : Fin m → Fin n → ℂ) : 0 ≤ _root_.PositivityTheory.Rg.Sw.FFTSteps.CA.sq x := by sorry

alias «PositivityTheory».«Rg».«Sw».«FFTSteps».«CA».«sq_nonneg'» := P2M_PositivityTheory_Rg_Sw_FFTSteps_CA_sq_nonneg__4cabea764ab7
