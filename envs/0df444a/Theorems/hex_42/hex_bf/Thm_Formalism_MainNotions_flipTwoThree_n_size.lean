-- Prove2me | Theorems.hex_42.hex_bf.Thm_Formalism_MainNotions_flipTwoThree_n_size
-- name    : Formalism.MainNotions.flipTwoThree.n_size
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:30.957583+00:00
-- url     : https://prove2.me/theorems/42bfaa29-f45d-5a84-84e2-c7373be4b229
-- title:
--   flip Two Three: n size
-- statement:
--   The flip Two Three construction uses the n size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2303-L2331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2303-L2331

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
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.n_size {D : D7} {u : D.what₂.Word} {Cn x b L b' Sc eta : ℝ}
    (hN : Nums D (Tu D u) (D.host.g 0) (D.host.g 1) Cn x b L b' Sc eta) (hW : Wts D u Cn x b b' Sc eta)
    (i : ℕ) (hi : i < D.R.m) (n : D.what₂.Tau → ℕ) (hnR : ∀ τ, (n τ : ℝ) = (absQ (nuLift D u τ i) : ℝ)) (τ : D.what₂.Tau) :
    Real.log (max 1 ((n τ : ℝ) / ((D.R.N i : ℝ) * D.R.N (i + 1)))) ≤ (Cn + 4) * L := by sorry
