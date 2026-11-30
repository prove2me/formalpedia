-- Prove2me | Theorems.hex_40.hex_06.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_subR_X_false
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.subR_X_false
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:27:10.686516+00:00
-- url     : https://prove2.me/theorems/4006e573-0ec2-4396-8d59-921089a6bb36
-- title:
--   CA: sub R X false
-- statement:
--   The CA construction uses the sub R X false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L28-L30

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

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.subR_X_false (u : Matrix (Fin m) (Fin m) ℂ) (a : Fin m) (i : Fin n) :
    subR u (X (a, i, false)) = ∑ b, C (u a b) * X (b, i, false) := by sorry
