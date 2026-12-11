-- Prove2me | Theorems.hex_3d.hex_18.Thm_GlobalTheory_CompanionTheory_PerfVB_vb_of_equiv
-- name    : GlobalTheory.CompanionTheory.PerfVB.vb_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:18:34.766489+00:00
-- url     : https://prove2.me/theorems/3d186216-8f7d-5e8f-b751-208277cc7140
-- title:
--   Perf VB: vb of equiv
-- statement:
--   The Perf VB construction uses the vb of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VbOfEquiv.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/VbOfEquiv.lean#L29-L34

import Mathlib
import Definitions.hex_c7.hex_02.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_H1DimGeAbelianDim
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_11.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSplittingGlobalGeneralizedInverseStatement
import Definitions.hex_a1.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmallLiftBaseChangeLocalStatement
import Definitions.hex_b1.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGeneralizedInverseOfUnitKernelStatement
import Definitions.hex_b1.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitComplexHomotopyDataStatement
import Definitions.hex_a5.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyDataCohomologyBaseChangeStatement
import Definitions.hex_3a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantFibreRankStalkRankStatement
import Definitions.hex_28.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModelComplexUnitElementStatement
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparisonMapsBijectiveFiniteStatement
import Definitions.hex_4e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModelComparisonDegreeOneBijectiveStatement
import Definitions.hex_61.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModelSteinOfComparisonStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseChangeMapCompositionStatement
import Definitions.hex_99.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseChangeMapIdentityStatement
import Definitions.hex_dc.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ComparisonDegreeOneTowerFormulaStatement
import Definitions.hex_da.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocalStatement
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VbOfEquiv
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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB

theorem GlobalTheory.CompanionTheory.PerfVB.vb_of_equiv {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (E : M ≃ₗ[R] N) {g : ℕ} (h : VB R M g) : VB R N g := by sorry
