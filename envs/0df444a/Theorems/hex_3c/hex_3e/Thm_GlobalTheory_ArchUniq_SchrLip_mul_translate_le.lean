-- Prove2me | Theorems.hex_3c.hex_3e.Thm_GlobalTheory_ArchUniq_SchrLip_mul_translate_le
-- name    : GlobalTheory.ArchUniq.SchrLip.mul_translate_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:31:08.680664+00:00
-- url     : https://prove2.me/theorems/3c3e0c01-62be-51eb-958b-5a4bca7986fc
-- title:
--   Schr Lip: mul translate le
-- statement:
--   The Schr Lip construction uses the mul translate le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L120-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerSmallTranslationContinuity.lean#L120-L171

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerSmallTranslationContinuity
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.SchrLip
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem GlobalTheory.ArchUniq.SchrLip.mul_translate_le (h : 𝓢(V, ℂ)) (L : V →L[ℝ] ℂ) (κ : ℂ) (hre : ∀ x, (L x + κ).re = 0)
    {τ A : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hA : 0 ≤ A) (hL : ‖L‖ ≤ τ * A) (hκ : ‖κ‖ ≤ τ * A)
    (c : V) (k m : ℕ) (y : V) :
    (1 + ‖y‖) ^ k * ‖iteratedFDeriv ℝ m (fun x => (Complex.exp (L x + κ) - 1) * h (x + c)) y‖ ≤
      τ * ((A + 1) ^ (m + 1) * 2 ^ m * (1 + ‖c‖) ^ (k + 1) * 2 ^ (k + 1) *
        (Finset.Iic (k + 1, m)).sup (fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2) h) := by sorry
