-- Prove2me | Theorems.hex_20.hex_30.Thm_GlobalTheory_HalfMax_exists_le_maj_of_iso
-- name    : GlobalTheory.HalfMax.exists_le_maj_of_iso
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:37.446246+00:00
-- url     : https://prove2.me/theorems/20309f43-8a0d-51d5-befb-af0af0c11631
-- title:
--   Half Max: exists le maj of iso
-- statement:
--   The Half Max construction uses the exists le maj of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L146-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsPosLowerBoundNearMax.lean#L146-L300

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_60.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodicSchwarzLemma
import Definitions.hex_76.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaximumBoundField
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPosLowerBoundNearMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex Filter ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Topology Real
open GlobalTheory
open GlobalTheory.HalfMax
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.HalfMax.exists_le_maj_of_iso (X : Data E r) (la : Wt X.Ψ r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ X.SS la, ∀ z0 ∈ X.dom,
      (∀ x ∈ X.dom, X.pnorm la P x ≤ 2 * X.pnorm la P z0) → 0 < X.pnorm la P z0 →
      ∀ v, X.IsIso v → ∃ τ : X.Ψ, ε ≤ X.c τ * X.maj z0 τ (Data.emb τ.1 v) := by sorry
