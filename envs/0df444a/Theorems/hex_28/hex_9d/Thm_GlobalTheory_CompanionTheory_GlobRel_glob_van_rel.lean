-- Prove2me | Theorems.hex_28.hex_9d.Thm_GlobalTheory_CompanionTheory_GlobRel_glob_van_rel
-- name    : GlobalTheory.CompanionTheory.GlobRel.glob_van_rel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:07:30.857706+00:00
-- url     : https://prove2.me/theorems/289d1e7f-c601-5e60-ba25-c04e5e638930
-- title:
--   Glob Rel: glob van rel
-- statement:
--   The Glob Rel construction uses the glob van rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingForUpwardClosedCover.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechVanishingForUpwardClosedCover.lean#L39-L61

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_2b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCoverStatement
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequenceStatement
import Definitions.hex_ae.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphismStatement
import Definitions.hex_e2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIffStatement
import Definitions.hex_47.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechCohomologyFullSubcategoryIsoStatement
import Definitions.hex_fb.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingForUpwardClosedCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlobRel

theorem GlobalTheory.CompanionTheory.GlobRel.glob_van_rel : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R) {ι : Type} [Fintype ι]
    (W : ι → ObjectProperty C) (hW : ∀ α ⦃T T' : C⦄, (T ⟶ T') → W α T → (∃ β, W β T') → W α T') (s : ℕ),
    ((∀ S : Finset ι, S.Nonempty → ∀ j < s, Subsingleton (HU F (capS W S) j)) →
      ∀ j < s, Subsingleton (CH.H ((ObjectProperty.ι fun T : C => ∃ α, W α T) ⋙ F) j)) ∧
    ((∀ S : Finset ι, S.Nonempty → ∀ j, Subsingleton (HU F (capS W S) j)) →
      ∀ j, Subsingleton (CH.H ((ObjectProperty.ι fun T : C => ∃ α, W α T) ⋙ F) j)) ∧
    ((∀ S : Finset ι, S.Nonempty → ∀ j > s, Subsingleton (HU F (capS W S) j)) →
      ∀ j, s + Fintype.card ι ≤ j → Subsingleton (CH.H ((ObjectProperty.ι fun T : C => ∃ α, W α T) ⋙ F) j)) := by sorry
