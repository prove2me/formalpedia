-- Prove2me | Theorems.hex_1b.hex_51.Thm_Formalism_MainNotions_LemmaBAlt_X_mem_goodSub
-- name    : Formalism.MainNotions.LemmaBAlt.X_mem_goodSub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T06:47:33.470825+00:00
-- url     : https://prove2.me/theorems/1b51bb31-ea23-4ff4-9b44-c616d3f72167
-- title:
--   Lemma BAlt: X mem good Sub
-- statement:
--   The Lemma BAlt construction uses the X mem good Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L50-L59

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {O : Type} [CommRing O] [IsDomain O] {σ : Type}

theorem Formalism.MainNotions.LemmaBAlt.X_mem_goodSub {w : O} {δ : (σ →₀ ℕ) → ℕ} {h0 : δ 0 = 0} {hadd : ∀ a b, δ (a + b) = δ a + δ b}
    (v : σ) (hv : δ (Finsupp.single v 1) = 0) : (X v : MvPolynomial σ (KK O)) ∈ goodSub w δ h0 hadd := by sorry
