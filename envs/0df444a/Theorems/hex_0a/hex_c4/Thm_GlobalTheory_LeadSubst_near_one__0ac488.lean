-- Prove2me | Theorems.hex_0a.hex_c4.Thm_GlobalTheory_LeadSubst_near_one__0ac488
-- name    : GlobalTheory.LeadSubst.near_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:31.507831+00:00
-- url     : https://prove2.me/theorems/0ac4880a-fb56-5742-a2b5-5052c7d17b39
-- title:
--   Lead Subst: near one
-- statement:
--   The Lead Subst construction uses the near one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstLeadingOfAgreeDegreeOne.lean#L53-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstLeadingOfAgreeDegreeOne.lean#L53-L62

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_c7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstLeadingOfAgreeDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.LeadSubst
open MvPowerSeries
variable {σ τ R : Type*} [CommRing R]

theorem GlobalTheory.LeadSubst.near_one {u v : MvPowerSeries τ R} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (h1 : ∀ γ : τ →₀ ℕ, γ.degree = 1 → coeff γ u = coeff γ v) : Near 1 u v := by sorry
