-- Prove2me | Theorems.hex_3d.hex_e5.Thm_GlobalTheory_NL_KillLevels_kill
-- name    : GlobalTheory.NL.KillLevels.kill
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:23:13.553565+00:00
-- url     : https://prove2.me/theorems/3de57146-d9b1-58b3-b1c0-1ff6f3054f8f
-- title:
--   Kill Levels: kill
-- statement:
--   The Kill Levels construction uses the kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdGammaSubJumpUnitsAnnihilatesQuotient.lean#L15-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdGammaSubJumpUnitsAnnihilatesQuotient.lean#L15-L93

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels

theorem GlobalTheory.NL.KillLevels.kill {β α M R : Type} [DecidableEq β] [Semiring R] [AddCommMonoid M] [Module R M]
    (Sub : ℤ → Submodule R M) (y : ℕ) (S : α → Prop) (E : α → ℤ → M)
    (c : ℤ → β) (hc : Function.Injective c)
    (P : Finset β → α → α) (op : β → α → α)
    (hP0 : ∀ x, P ∅ x = x)
    (hP : ∀ A d x, d ∈ A → P A x = P (A.erase d) (op d x))
    (hS : ∀ d x, S x → S (op d x))
    (hE : ∀ x, S x → ∀ j, E x j ∈ Sub j)
    (hstep : ∀ d x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      (∀ j < k, E (op d x) j ∈ Sub (j - y)) ∧ (d = c k → E (op d x) k ∈ Sub (k - y))) :
    ∀ A x k, S x → (∀ j < k, E x j ∈ Sub (j - y)) →
      (∀ k', k ≤ k' → ¬ Sub k' ≤ Sub (k' - y) → c k' ∈ A) → ∀ j, E (P A x) j ∈ Sub (j - y) := by sorry
