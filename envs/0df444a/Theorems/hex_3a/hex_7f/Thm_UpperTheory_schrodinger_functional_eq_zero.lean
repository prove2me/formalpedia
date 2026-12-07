-- Prove2me | Theorems.hex_3a.hex_7f.Thm_UpperTheory_schrodinger_functional_eq_zero
-- name    : UpperTheory.schrodinger_functional_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:44.739479+00:00
-- url     : https://prove2.me/theorems/3a7f32fc-958c-5120-83fb-140b61ed6854
-- title:
--   Upper Theory: schrodinger functional eq zero
-- statement:
--   The Upper Theory construction uses the schrodinger functional eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchrodingerFunctionalEqZero.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/SchrodingerFunctionalEqZero.lean#L8-L13

import Mathlib
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_41.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalZero
import Definitions.hex_f0.hex_d3.Def_Development_AutomorphicArithmetic_DivisorFrames_SchrodingerFunctionalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.schrodinger_functional_eq_zero :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (P : V → V → ℝ),
        GlobalTheory.ArchUniq.IsPairing P → ∀ g : SchwartzMap V ℂ, g ≠ 0 → ∀ l : SchwartzMap V ℂ →L[ℂ] ℂ,
        (∀ (w : V × V) (f : SchwartzMap V ℂ), ⇑f = GlobalTheory.ArchUniq.schrF P w ⇑g → l f = 0) → l = 0 := by sorry
