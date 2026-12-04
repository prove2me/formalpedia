-- Prove2me | Theorems.hex_0d.hex_76.Thm_GroundTheory_PAdicHodge_cyclGaloisTiltEquiv_fixes_iff
-- name    : GroundTheory.PAdicHodge.cyclGaloisTiltEquiv_fixes_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:43.160723+00:00
-- url     : https://prove2.me/theorems/0d766f1f-7f9d-57c9-8b34-7e3112a38100
-- title:
--   PAdic Hodge: cycl Galois Tilt Equiv fixes iff
-- statement:
--   The PAdic Hodge construction uses the cycl Galois Tilt Equiv fixes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FWCyclotomic.lean#L99-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FWCyclotomic.lean#L99-L106

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_PAdicHodge_FWCyclotomicNorm
import Definitions.hex_72.hex_51.Def_GroundTheory_PAdicHodge_FontaineWintenberger
import Definitions.hex_06.hex_76.Def_GroundTheory_PAdicHodge_PerfectoidCriterion
import Definitions.hex_73.hex_e6.Def_GroundTheory_PAdicHodge_FWCyclotomic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable (p : ℕ) [Fact p.Prime]
local notation "K∞" => cyclComplete p
local notation "K∞♭" => Tilt (cyclComplete p) NormedField.valuation (normInteger (cyclComplete p))
  normInteger_integers p

theorem GroundTheory.PAdicHodge.cyclGaloisTiltEquiv_fixes_iff (L : IntermediateField K∞ ℂ_[p]) [FiniteDimensional K∞ L]
    (σ : algebraicClosure K∞ ℂ_[p] ≃ₐ[K∞] algebraicClosure K∞ ℂ_[p]) :
    (∀ y : algebraicClosure K∞♭ (Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p])
        normInteger_integers p),
        (y : Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p) ∈
          tiltIntermediateField p L → cyclGaloisTiltEquiv p σ y = y) ↔
      (∀ x : algebraicClosure K∞ ℂ_[p], (x : ℂ_[p]) ∈ L → σ x = x) := by sorry
