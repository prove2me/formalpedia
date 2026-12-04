-- Prove2me | Theorems.hex_31.hex_fa.Thm_CrystallineSemistableComparison_Pb_leC_shift
-- name    : CrystallineSemistableComparison.Pb.leC_shift
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T19:33:43.358845+00:00
-- url     : https://prove2.me/theorems/31fa3e98-1062-5059-9138-2cb7f3228324
-- title:
--   Pb: le C shift
-- statement:
--   The Pb construction uses the le C shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SplittingFieldLattices/SplitField.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SplittingFieldLattices/SplitField.lean#L27-L29

import Mathlib
import Definitions.hex_54.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasisBOfBcOn
import Definitions.hex_94.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapOAffine
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Definitions.hex_92.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensTransportSymm
import Definitions.hex_6b.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PdPBotPos
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBase
import Definitions.hex_f3.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgPullSqC
import Definitions.hex_70.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparison
import Definitions.hex_eb.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltration
import Definitions.hex_22.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingTensorFiltration
import Definitions.hex_86.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverField
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_d3.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_SplitField
import Theorems.hex_45.hex_9a.Thm_GlobalTheory_CompanionTheory_LecShift_leC_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb

theorem CrystallineSemistableComparison.Pb.leC_shift : ∀ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (l s : ℕ) (𝒱 : Set X.Opens) (i : ℕ) (a : A), a ∈ pdP γ i → ∀ r : ℤ,
    (smO γ q l s 𝒱).LeC a (sFil _ (r - i)) (sFil _ r) := by sorry
