-- Prove2me | Theorems.hex_45.hex_9a.Thm_GlobalTheory_CompanionTheory_LecShift_leC_shift
-- name    : GlobalTheory.CompanionTheory.LecShift.leC_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T13:43:42.278158+00:00
-- url     : https://prove2.me/theorems/459a0505-9d3a-560f-a3b4-9b111370cbed
-- title:
--   Lec Shift: le C shift
-- statement:
--   The Lec Shift construction uses the le C shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarMultiplicationShiftsFiltration.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScalarMultiplicationShiftsFiltration.lean#L10-L17

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_eb.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LecShift

theorem GlobalTheory.CompanionTheory.LecShift.leC_shift : ∀ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens) (i : ℕ) (a : A), a ∈ pdP γ i → ∀ r : ℤ,
    (smO γ q l s 𝒱).LeC a (sFil _ (r - i)) (sFil _ r) := by sorry
