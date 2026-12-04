-- Prove2me | Theorems.hex_24.hex_41.Thm_GlobalTheory_NL_GradedLat_graded_of_full
-- name    : GlobalTheory.NL.GradedLat.graded_of_full
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:13.689482+00:00
-- url     : https://prove2.me/theorems/24414890-8620-5edf-9cfe-e890ffbb9cbf
-- title:
--   Graded Lat: graded of full
-- statement:
--   The Graded Lat construction uses the graded of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L131-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionLatticeGradedOfLevelLe.lean#L131-L184

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.GradedLat.graded_of_full (u : L) (D : Submodule L M) (Λ : Submodule L (ℤ → M)) (hu : u ≠ 0)
    (hr : ∀ k : ℤ, k ≠ 0 → u ^ k ≠ 1) (hF : Full D Λ)
    (hc : ∀ f ∈ Λ, (∀ k, f k ∈ D) ∧ ∃ m : ℤ, ∀ k < m, f k = 0)
    (hγ : ∀ x ∈ Λ, (fun k => u ^ k • x k) ∈ Λ) : Graded Λ := by sorry
