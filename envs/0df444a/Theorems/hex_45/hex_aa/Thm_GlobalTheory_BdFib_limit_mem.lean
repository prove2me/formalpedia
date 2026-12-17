-- Prove2me | Theorems.hex_45.hex_aa.Thm_GlobalTheory_BdFib_limit_mem
-- name    : GlobalTheory.BdFib.limit_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:37.466438+00:00
-- url     : https://prove2.me/theorems/45aa7796-2d89-5abd-89e9-131836cf77f8
-- title:
--   Bd Fib: limit mem
-- statement:
--   The Bd Fib construction uses the limit mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeFieldUniformBase.lean#L84-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieLatticeFieldUniformBase.lean#L84-L148

import Mathlib
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamGramPosSemidef
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_6a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCoordLat
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_13.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLeastHermLength
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_dd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieBasisSmoothCommGroupSchemeField
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPointTangentBaseChange
import Definitions.hex_db.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegralChangeStatement
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentialKernelsIsHolomorphicLatticeFamily
import Definitions.hex_17.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubicalWeilPairingTorsionConstHolomorphicFamily
import Definitions.hex_d8.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRiemannFormPeriodChartGenericFibre
import Definitions.hex_ff.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointDefinedOverNumberFieldStatement
import Definitions.hex_2a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointFibreOverNumberFieldStatement
import Definitions.hex_99.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFibreOfNumberFieldPointStatement
import Definitions.hex_ac.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreChangeOfPolarizedFieldStatement
import Definitions.hex_8a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreCharacterRankEqTorusRankStatement
import Definitions.hex_d5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelAfterExtensionStatement
import Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianModelLocalizationTransferStatement
import Definitions.hex_04.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianPartTangentSurjectionStatement
import Definitions.hex_f6.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianMapCochainFrameIndependenceStatement
import Definitions.hex_a7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianIntegralModelTangentStatement
import Definitions.hex_30.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CochainFrameExtendsIntegrallyStatement
import Definitions.hex_7a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralTangentCoefficientsIntegralStatement
import Definitions.hex_62.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianLieBasisComparisonStatement
import Definitions.hex_83.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCoverTorusSplitStatement
import Definitions.hex_86.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEmbeddingClosedAllFibresStatement
import Definitions.hex_60.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionOpenLocusStatement
import Definitions.hex_fd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicPointLiftsAlongFiniteStatement
import Definitions.hex_38.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundTorusPointsStatement
import Definitions.hex_74.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormConjugatePointsStatement
import Definitions.hex_6a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformizationAtPointStatement
import Definitions.hex_0a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBoundStatement
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialMapHolomorphicUniformizationStatement
import Definitions.hex_99.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartDerivativeBoundStatement
import Definitions.hex_41.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieLatticeFieldUniformBase
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj Matrix Topology
open Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CubeFib GlobalTheory.LieMet GlobalTheory.LieHt GlobalTheory.LocM.Frm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.Toroidal GlobalTheory.HeightParts GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.BdFib
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BdFib
open GlobalTheory.IndefiniteRowSideFullHecke.HodgePeriodGram Filter

theorem GlobalTheory.BdFib.limit_mem {n a g rk : ℕ} (ha : a ≤ n) {τ₀ : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    {B : Fin a → Matrix (Fin g) (Fin g) ℤ} (hP : IsPeriodChart rk τ₀ B) {K : (Fin n → ℂ) → Set (Fin g → ℂ)}
    (hK : IsLatFam (Metric.ball 0 1) K) (Dn : ℂ)
    (h : ∀ z ∈ Metric.ball (0 : Fin n → ℂ) 1, (∀ i, z (Fin.castLE ha i) ≠ 0) → ∀ large₂ : Fin a → ℂ,
      (∀ i, Complex.exp (large₂ i) = z (Fin.castLE ha i)) → ∀ m m' : Fin g → ℤ,
      Dn • ((fun i => (m i : ℂ)) + period τ₀ B z large₂ *ᵥ fun i => (m' i : ℂ)) ∈ K z)
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : Fin n → ℂ) 1) (m m' : Fin g → ℤ)
    (hm : ∀ i, z₀ (Fin.castLE ha i) = 0 → B i *ᵥ m' = 0) :
    Dn • ((fun i => (m i : ℂ)) + period τ₀ B z₀ (fun i => Complex.log (z₀ (Fin.castLE ha i))) *ᵥ fun i => (m' i : ℂ)) ∈
      K z₀ := by sorry
