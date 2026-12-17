-- Prove2me | Theorems.hex_10.hex_37.Thm_P2M_ChowFormHeightComparison__CF_le_dim_quotient_horizontal_bc1b187d55d3
-- name    : P2M_ChowFormHeightComparison__CF_le_dim_quotient_horizontal_bc1b187d55d3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:35:07.543557+00:00
-- url     : https://prove2.me/theorems/1037cb73-cc5a-59c4-997d-00626e812eca
-- title:
--   P2 M Chow Form Height Comparison  CF le dim quotient horizontal bc1b187d55d3: P2 M Chow Form Height Comparison  CF le dim quotient horizontal bc1b187d55d3
-- statement:
--   The P2 M Chow Form Height Comparison  CF le dim quotient horizontal bc1b187d55d3 construction uses the P2 M Chow Form Height Comparison  CF le dim quotient horizontal bc1b187d55d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/LeDimQuotientHorizontal.lean#L22-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/LeDimQuotientHorizontal.lean#L22-L68

import Mathlib
import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_31.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RingKrullDimQuotientAddOneOfMemMinimalPrimesSup
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_56.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimQuotientMinimalPrimeOverL
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_fd.hex_29.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_LeDimQuotientHorizontal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry TensorProduct ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem P2M_ChowFormHeightComparison__CF_le_dim_quotient_horizontal_bc1b187d55d3 (A : Type) [CommRing A] [IsDomain A] [CharZero A] [Algebra.FiniteType ℤ A]
    (q : Ideal A) [q.IsPrime] (hq : q.height ≤ 1) (hinj : Function.Injective (algebraMap ℤ (A ⧸ q))) {d : ℕ}
    (hd : Algebra.trdeg ℤ A = d) : (d : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ q) := by sorry

alias «ChowFormHeightComparison₂».«CF».«le_dim_quotient_horizontal» := P2M_ChowFormHeightComparison__CF_le_dim_quotient_horizontal_bc1b187d55d3
