-- Prove2me | Theorems.hex_17.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_segreMap_monomial_isMultiHomog_10120c907308
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_segreMap_monomial_isMultiHomog_10120c907308
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:20:01.249059+00:00
-- url     : https://prove2.me/theorems/178e757d-220a-4914-b7a9-f52d0d33ad49
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel segre Map monomial is Multi Homog 10120c907308: P2 M Ground Theory Heights  Heights Hilbert Samuel segre Map monomial is Multi Homog 10120c907308
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel segre Map monomial is Multi Homog 10120c907308 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel segre Map monomial is Multi Homog 10120c907308 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegrePrime.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSegrePrime.lean#L13-L36

import Mathlib
import Definitions.hex_ad.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegrePrime
import Definitions.hex_1c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSegrePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} (F : Type) [Field F]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_segreMap_monomial_isMultiHomog_10120c907308 (d : ((_ : Unit) × ((k : K) → ι k)) →₀ ℕ) (a : F) :
    IsMultiHomog (segreMap F (monomial d a))
      (fun _ => Finsupp.weight (blockWeight (fun _ : Unit => ∀ k, ι k)) d ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«segreMap_monomial_isMultiHomog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_segreMap_monomial_isMultiHomog_10120c907308
