-- Prove2me | Theorems.hex_11.hex_1f.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_evX_Qp_act
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.evX_Qp_act
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:18:38.54653+00:00
-- url     : https://prove2.me/theorems/111f0679-9d77-410f-8c9f-582b24a93fda
-- title:
--   CA: ev X Qp act
-- statement:
--   The CA construction uses the ev X Qp act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L128-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L128-L137

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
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
variable (ε : Fin m → Bool)

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.evX_Qp_act {w : Matrix (Fin m) (Fin m) ℂ} (hw : w ∈ Formalism.REAL.Kset ε) (i j : Fin n) (x : Fin m → Fin n → ℂ) :
    evX (Qp ε i j) (act w x) = evX (Qp ε i j) x := by sorry
