-- Prove2me | Theorems.hex_3b.hex_fb.Thm_GlobalTheory_AxLemma_ax_lemma_complete
-- name    : GlobalTheory.AxLemma.ax_lemma_complete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:35:02.91415+00:00
-- url     : https://prove2.me/theorems/3bfbb029-75ab-5fb0-90fe-5042b2b61cf4
-- title:
--   Ax Lemma: ax lemma complete
-- statement:
--   The Ax Lemma construction uses the ax lemma complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AxLemmaPadicComplexFixedElementApproximation.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AxLemmaPadicComplexFixedElementApproximation.lean#L11-L36

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_a9.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedOrbitHasNearbyFixedPoint
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_b5.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AxLemmaPadicComplexFixedElementApproximation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.AxLemma

theorem GlobalTheory.AxLemma.ax_lemma_complete : ∀ (l : ℕ) [Fact l.Prime], ∃ c : ℝ, 0 < c ∧ ∀ (H : Subgroup (GQ l)) (y : ℂ_[l]) (r : ℝ), 0 < r → (∀ g ∈ H, ‖Per.σC g y - y‖ ≤ r) → ∃ z : Om l, (∀ g ∈ H, g z = z) ∧ ‖y - (z : ℂ_[l])‖ ≤ c * r := by sorry
