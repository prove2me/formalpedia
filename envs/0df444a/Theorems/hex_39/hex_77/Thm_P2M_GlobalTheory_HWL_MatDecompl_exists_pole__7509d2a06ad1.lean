-- Prove2me | Theorems.hex_39.hex_77.Thm_P2M_GlobalTheory_HWL_MatDecompl_exists_pole__7509d2a06ad1
-- name    : P2M_GlobalTheory_HWL_MatDecompl_exists_pole__7509d2a06ad1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:35:10.489518+00:00
-- url     : https://prove2.me/theorems/3977b62c-a307-5995-81de-5793bad30ce4
-- title:
--   P2 M Global Theory HWL Mat Decompl exists pole  7509d2a06ad1: P2 M Global Theory HWL Mat Decompl exists pole  7509d2a06ad1
-- statement:
--   The P2 M Global Theory HWL Mat Decompl exists pole  7509d2a06ad1 construction uses the P2 M Global Theory HWL Mat Decompl exists pole  7509d2a06ad1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L329-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesOfPrecomplete.lean#L329-L333

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
variable {τ : A} (hτ : ι τ = t) (ht : IsUnit t) (hp : 2 ≤ p) {φ : R →+* R}
  (h3 : ∀ m x, Near ι p t m x → Near ι p t (p * m) (φ x)) {S : Subring R}
  (meet : ∀ x, (∀ m, Near ι p t m x) → ∃ r, x = (p : R) * r)
  (comp : ∀ (k : ℕ) (f : ℕ → R), (∀ i, f i ∈ S) → (∀ i, Near ι p t (i + k) (f i)) →
    ∃ x ∈ S, ∀ m, Near ι p t (m + k) (x - ∑ i ∈ Finset.range m, f i))
  (hφS : ∀ x ∈ S, φ x ∈ S) {io : E →+* R} (hioS : ∀ e, io e ∈ S)
  (hD : ∀ x ∈ modSub io p, φ x ∈ modSub io p)
  (hpole : ∀ x, ∃ k, Near ι p t 0 (t ^ k * x))
  (h2 : ∀ x ∈ S, ∀ m, ∃ u ∈ perfSub φ (modSub io p) hD, Near ι p t m (x - u))
include hτ hpole
omit [DecidableEq n]

theorem P2M_GlobalTheory_HWL_MatDecompl_exists_pole__7509d2a06ad1 (F G : Matrix n n R) :
    ∃ K, NearM ι p t 0 (t ^ K • F) ∧ NearM ι p t 0 (t ^ K • G) := by sorry

alias «GlobalTheory».«HWL».«MatDecompl».«exists_pole₂» := P2M_GlobalTheory_HWL_MatDecompl_exists_pole__7509d2a06ad1
