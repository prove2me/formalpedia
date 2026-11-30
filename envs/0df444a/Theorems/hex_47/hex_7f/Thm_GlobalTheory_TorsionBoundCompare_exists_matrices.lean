-- Prove2me | Theorems.hex_47.hex_7f.Thm_GlobalTheory_TorsionBoundCompare_exists_matrices
-- name    : GlobalTheory.TorsionBoundCompare.exists_matrices
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:39:36.669956+00:00
-- url     : https://prove2.me/theorems/477f685a-5fa8-532a-b178-fdf7272f1ec9
-- title:
--   Torsion Bound Compare: exists matrices
-- statement:
--   The Torsion Bound Compare construction uses the exists matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L76-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L76-L101

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {Z O R M J ι : Type} [CommRing Z] [CommRing O] [CommRing R] [Algebra Z O] [Algebra Z R]
  [AddCommGroup M] [Module O M] [Fintype J] [Fintype ι] (o : Module.Basis J Z O) {r : ℕ}
  (e : Fin r ≃ ι × J)

theorem GlobalTheory.TorsionBoundCompare.exists_matrices (A : Subring R) (ξ : R) (hξ : IsUnit ξ) (M₀ h₀ : ℕ)
    (n n' : Fin r → (O ⊗[Z] R) ⊗[O] M) (hn : Function.Injective (cmb n))
    (h1 : ∀ k, ∃ a, (∀ j, a j ∈ A) ∧ ((1 : O) ⊗ₜ[Z] (ξ ^ M₀) : O ⊗[Z] R) • n' k = cmb n a)
    (h2 : ∀ k, ∃ a, (∀ j, a j ∈ A) ∧ ((1 : O) ⊗ₜ[Z] (ξ ^ h₀) : O ⊗[Z] R) • n k = cmb n' a) :
    ∃ Pm Pi : Matrix (Fin r) (Fin r) R, Pm * Pi = 1 ∧ Pi * Pm = 1 ∧
      (∀ i, n' i = cmb n (Pm i)) ∧ (∀ i j, ξ ^ M₀ * Pm i j ∈ A) ∧ (∀ i j, ξ ^ h₀ * Pi i j ∈ A) := by sorry
