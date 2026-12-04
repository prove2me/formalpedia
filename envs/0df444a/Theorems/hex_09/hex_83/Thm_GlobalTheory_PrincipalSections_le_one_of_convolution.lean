-- Prove2me | Theorems.hex_09.hex_83.Thm_GlobalTheory_PrincipalSections_le_one_of_convolution
-- name    : GlobalTheory.PrincipalSections.le_one_of_convolution
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:48:47.235716+00:00
-- url     : https://prove2.me/theorems/098374b1-6dcf-5710-9288-8df5a70dc97c
-- title:
--   Principal Sections: le one of convolution
-- statement:
--   The Principal Sections construction uses the le one of convolution property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankPrincipalPolarisationSectionModuleLeOne.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/FinrankPrincipalPolarisationSectionModuleLeOne.lean#L21-L32

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyZeroEquivSections
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_68.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProdStatement
import Definitions.hex_74.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechCohomologyFinrankStatement
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PrincipalSections

theorem GlobalTheory.PrincipalSections.le_one_of_convolution (a b : ℕ → ℕ) (g : ℕ)
    (h : ∀ n, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, a x.1 * b x.2 = if n = g then 1 else 0) :
    a 0 ≤ 1 := by sorry
