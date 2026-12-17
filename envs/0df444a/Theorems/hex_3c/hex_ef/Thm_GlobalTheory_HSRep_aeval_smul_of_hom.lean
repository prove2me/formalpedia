-- Prove2me | Theorems.hex_3c.hex_ef.Thm_GlobalTheory_HSRep_aeval_smul_of_hom
-- name    : GlobalTheory.HSRep.aeval_smul_of_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:24:29.447122+00:00
-- url     : https://prove2.me/theorems/3cef7745-8521-5b8c-87b9-d68ab84ec6c4
-- title:
--   HSRep: aeval smul of hom
-- statement:
--   The HSRep construction uses the aeval smul of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsEqSumAevalBoundedIntCoeffAmple.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionsEqSumAevalBoundedIntCoeffAmple.lean#L27-L33

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousHermSectionValueMulConjAndNormBoundedStatement
import Definitions.hex_59.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusAmpleSectionIsAffineModelStatement
import Definitions.hex_0b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionQuotientsTranscendenceBasisBasepointFreeStatement
import Definitions.hex_e8.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldBasisOfSectionsStatement
import Definitions.hex_88.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBoundStatement
import Definitions.hex_6d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralQuotientRingSectionTupleLocusStatement
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousIntTraceSectionTupleStatement
import Definitions.hex_30.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAevalTraceFormLeFibreValuesStatement
import Definitions.hex_91.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjArithFunctionFieldCharZeroTrdegStatement
import Definitions.hex_9f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularNonvanishingLocusSectionPropertiesStatement
import Definitions.hex_d1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionsMulMemNormMul
import Definitions.hex_a5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermPairPowSectionMemAndNormPow
import Definitions.hex_7c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsEqSumAevalBoundedIntCoeffAmple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSRep
open MvPolynomial

theorem GlobalTheory.HSRep.aeval_smul_of_hom {σ K : Type} [CommRing K] {d : ℕ} {P : MvPolynomial σ ℤ} (hP : P.IsHomogeneous d)
    (c : K) (y : σ → K) : aeval (c • y) P = c ^ d * aeval y P := by sorry
