-- Prove2me | Theorems.hex_0f.hex_f9.Thm_Formalism_MainNotions_flipTwoThree_b_meanK
-- name    : Formalism.MainNotions.flipTwoThree.b_meanK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:04:26.465881+00:00
-- url     : https://prove2.me/theorems/0ff90417-1d12-531b-9815-40967b1e219e
-- title:
--   flip Two Three: b mean K
-- statement:
--   The flip Two Three construction uses the b mean K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L738-L898
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L738-L898

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_meanK (Cn Cper Cth C2 : ℝ) : ∃ C : ℝ, ∀ (D : D7) (x : ℝ), adm1 D Cn Cper x → adm2 D Cn Cth x →
    ∀ (u : D.what₂.Word) (b L b' Sc eta : ℝ),
    Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta → Wts D u Cn x b b' Sc eta →
    ∀ j < D.R.m, (∑ s, Z1rhs D u C2 L j s) / (Fintype.card (D.what₂.LL →+* ℂ) : ℝ) ≤
      (∑ t ∈ tops D, (aT D u t * Real.log (aT D u t) - aT D u t - aT D u t * logOm D t)) + LOW D u j +
        C * D.R.f * D.R.N D.R.m * b' * L := by sorry
