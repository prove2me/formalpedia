-- Prove2me | Theorems.hex_38.hex_21.Thm_GlobalTheory_FourierDecay_pairL_dirv
-- name    : GlobalTheory.FourierDecay.pairL_dirv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:23:17.218102+00:00
-- url     : https://prove2.me/theorems/3821dbe4-f5cd-5eb5-b55a-e63ba089be6e
-- title:
--   Fourier Decay: pair L dirv
-- statement:
--   The Fourier Decay construction uses the pair L dirv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FourierTransformUniformRapidDecayFamily.lean#L85-L96

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FourierTransformUniformRapidDecayFamily
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.ThetaPoisson GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ComplexConjugate nonZeroDivisors ContDiff
noncomputable section
open Real Complex
open scoped FourierTransform
open GlobalTheory GlobalTheory.FourierDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem GlobalTheory.FourierDecay.pairL_dirv (u : Fin n → Cinf E) (k : Fin n × InfinitePlace E × Bool) :
    pairL u (dirv k) = 2 * ((if k.2.2 then I else 1) * u k.1 k.2.1).re := by sorry
