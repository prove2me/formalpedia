-- Prove2me | Theorems.hex_29.hex_f5.Thm_GlobalTheory_Cyc_CocycleCount_card_invariants_twistedDual_charRep_le_pow
-- name    : GlobalTheory.Cyc.CocycleCount.card_invariants_twistedDual_charRep_le_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:49:44.871601+00:00
-- url     : https://prove2.me/theorems/29f58dd8-8873-48fd-a374-21fc2e7f1fb7
-- title:
--   Cocycle Count: card invariants twisted Dual char Rep le pow
-- statement:
--   The Cocycle Count construction uses the card invariants twisted Dual char Rep le pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCocyclesCharRepModPowLeOfDuality.lean#L75-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCocyclesCharRepModPowLeOfDuality.lean#L75-L122

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardAddMonoidHomZmodLe
import Definitions.hex_f8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesCharRepModPowLeOfDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cyc GlobalTheory.Cyc.TwistLift ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.CocycleCount
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G]

theorem GlobalTheory.Cyc.CocycleCount.card_invariants_twistedDual_charRep_le_pow (χ ψ : G →* ℤ_[l]ˣ) (N r : ℕ)
    (g₀ : G) (hg : ‖(χ g₀ : ℤ_[l]) * (ψ g₀⁻¹ : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(N : ℤ))) :
    Finite (H0 ((twDual (redChar χ r) (charRep (redChar ψ r))).comp (MonoidHom.id G))) ∧
    Nat.card (H0 ((twDual (redChar χ r) (charRep (redChar ψ r))).comp (MonoidHom.id G))) ≤
      l ^ N := by sorry
