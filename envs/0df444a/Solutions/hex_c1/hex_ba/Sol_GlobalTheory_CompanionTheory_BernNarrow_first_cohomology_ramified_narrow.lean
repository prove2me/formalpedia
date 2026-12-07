-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BernNarrow.first_cohomology_ramified_narrow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:18:03.862895+00:00
-- url     : https://prove2.me/submissions/376b9c5e-d9b7-44bf-99c0-6683afcf4f9f

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_cb.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMultiplicityOneIrreducibleGL
import Theorems.hex_a4.hex_19.Thm_GlobalTheory_CompanionTheory_BernNarrow_ramifiedMultiplicityOne_of_bernstein
import Theorems.hex_e1.hex_72.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_ramifiedMultiplicityOne_of_bernstein


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BernNarrow
open GlobalTheory.PRep GlobalTheory.SmGL
namespace GlobalTheory.CompanionTheory.BernNarrow
theorem _root_.solution (NB : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : ℕ) (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ → IsUnitaryChar χ₂ → (a ≠ b ∨ χ₁ ≠ χ₂) → (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible) : PositivityTheory.ThKG.Loc.RamifiedMultiplicityOne :=
  ramifiedMultiplicityOne_of_bernstein NB
end GlobalTheory.CompanionTheory.BernNarrow
