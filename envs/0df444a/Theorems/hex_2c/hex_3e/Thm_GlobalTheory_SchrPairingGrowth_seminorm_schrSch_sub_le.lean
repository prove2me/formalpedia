-- Prove2me | Theorems.hex_2c.hex_3e.Thm_GlobalTheory_SchrPairingGrowth_seminorm_schrSch_sub_le
-- name    : GlobalTheory.SchrPairingGrowth.seminorm_schrSch_sub_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:26:51.682425+00:00
-- url     : https://prove2.me/theorems/2c3e05b3-a72c-543c-939f-4665475b60cc
-- title:
--   Schr Pairing Growth: seminorm schr Sch sub le
-- statement:
--   The Schr Pairing Growth construction uses the seminorm schr Sch sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSeminormPolynomialGrowth.lean#L20-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSeminormPolynomialGrowth.lean#L20-L42

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRApply
import Definitions.hex_d3.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBound
import Definitions.hex_31.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSeminormPolynomialGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.SchrPairingGrowth
open GlobalTheory.SchrPairing
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrPairingGrowth.seminorm_schrSch_sub_le {P : V → V → ℝ} (hP : GlobalTheory.ArchUniq.IsPairing P)
    (p : Seminorm ℂ 𝓢(V, ℂ)) (hp : Continuous p) :
    ∃ (q₁ q₂ q₃ : Seminorm ℂ 𝓢(V, ℂ)) (M₁ M₂ M₃ : ℕ), ∀ (w : V × V) (g : 𝓢(V, ℂ)),
      p (schrSch hP w g - g) ≤ (‖pairR hP w.2‖ + |P w.1 w.2 / 2|) * (1 + ‖pairR hP w.2‖) ^ M₁ *
          (‖w.1‖ * (1 + ‖w.1‖) ^ M₃ * q₃ g + q₁ g) + ‖w.1‖ * (1 + ‖w.1‖) ^ M₂ * q₂ g := by sorry
