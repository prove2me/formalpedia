-- Prove2me | Theorems.hex_33.hex_b4.Thm_GlobalTheory_CompanionTheory_PerfectSecondCohomology_core
-- name    : GlobalTheory.CompanionTheory.PerfectSecondCohomology.core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:06:01.493595+00:00
-- url     : https://prove2.me/theorems/33b48606-9b37-596f-80bd-fa7aa83d1e91
-- title:
--   Perfect Second Cohomology: core
-- statement:
--   The Perfect Second Cohomology construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L447-L565
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCohomologyComparisonSurjective.lean#L447-L565

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndKerBaseChangeOfForallResidueField
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_a3.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCohomologyComparisonSurjective
import Theorems.hex_fc.hex_00.Thm_GlobalTheory_CechDR_IsPull1_cup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfectSecondCohomology
variable {R : Type} [CommRing R] {C : Type} [Category.{0} C] [Finite C] [∀ T T' : C, Finite (T ⟶ T')]

theorem GlobalTheory.CompanionTheory.PerfectSecondCohomology.core (F : C ⥤ CommAlgCat.{0} R) (g : ℕ) (hP : Perf F) (hV : VB R (H1 F) g) (hBC : H1CommutesBaseChange F)
    (hW : ∀ (k : Type) [Field k] [Algebra R k], ∃ (F' : C ⥤ CommAlgCat.{0} k) (_ : BC F F'), Wedge F') :
    VB R (H2 F) (g.choose 2) ∧ Submodule.span R (Set.range fun x : H1 F × H1 F ↦ cup F x.1 x.2) = ⊤ := by sorry
