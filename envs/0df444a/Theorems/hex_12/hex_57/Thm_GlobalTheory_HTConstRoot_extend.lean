-- Prove2me | Theorems.hex_12.hex_57.Thm_GlobalTheory_HTConstRoot_extend
-- name    : GlobalTheory.HTConstRoot.extend
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T06:54:22.819089+00:00
-- url     : https://prove2.me/theorems/125744e7-a2c8-5f22-a46b-9aba80788cad
-- title:
--   HTConst Root: extend
-- statement:
--   The HTConst Root construction uses the extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRootUnitSectionAtPrime.lean#L55-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagRootUnitSectionAtPrime.lean#L55-L141

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ChernOn
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_36.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSmoothFunctionCInfAt
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_4a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurves
import Definitions.hex_39.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullback
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_65.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeLinearRootSum
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_a8.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DualRef
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsDualBundle
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_b2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNorms
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_d2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLog
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_b5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponents
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameStatement
import Definitions.hex_37.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeStatement
import Definitions.hex_64.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStatementHoldsStatement
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoveringPrintsAnyLevelStatement
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointCountOfEigenCovolumeHypothesesStatement
import Definitions.hex_31.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatementStatement
import Definitions.hex_47.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueStatementStatement
import Definitions.hex_f7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestPointStatementStatement
import Definitions.hex_d3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalStatementStatement
import Definitions.hex_6c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBoundStatement
import Definitions.hex_e5.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfCoverUnitAtStatement
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_3a.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_RamifiedPlaceAnyLevel
import Definitions.hex_a2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsChartPull
import Definitions.hex_61.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsNonzeroOfGenerator
import Definitions.hex_07.hex_93.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_HarmonicValueIntegrality
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagRootUnitSectionAtPrime
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_44.hex_4c.Thm_GlobalTheory_SS_StalkDer_extend
import Theorems.hex_3b.hex_3b.Thm_ReciprocityTheory_L2DbarEstimates_F_extend

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open scoped ENNReal Classical
open MvPolynomial GlobalTheory.ArInt
open CategoryTheory AlgebraicGeometry GlobalTheory GlobalTheory.Mean4O GlobalTheory.HermLB
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CechPic
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CoverNorm GlobalTheory.ArDegIndep.TieOther
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTConstRoot

theorem GlobalTheory.HTConstRoot.extend {F : Type} [Field F] [NumberField F] {Y : Var F} (V : GlobalTheory.Mean4O.Cover Y) (L : HermLB V.p) (f : Y.X → Y.Fn)
    (a : ∀ σ : F →+* ℂ, TrueGeo.Pts Y σ → ℝ) (lg : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ)
    (hN : Norms V L f a lg) (s : Y.Fn) (W : Y.X.Opens) (hW : genericPoint Y.X ∈ W) (v : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (hpv : (p : 𝓞 F) ∈ v.asIdeal) (ρ₀ : ℝ)
    (H : ∀ (e : TrueGeo.Ext v) (y : AlgPt Y), below y.1 ∈ W → UnitAt (below y.1) (s / f (below y.1)) ∧
      Real.log (e.w (TrueGeo.valAt y.1 (s / f (below y.1)))) + lg v e y = ρ₀) :
    (∀ x : Y.X, UnitAt x (s / f x)) ∧ ∀ (e : TrueGeo.Ext v) (y : AlgPt Y),
      Real.log (e.w (TrueGeo.valAt y.1 (s / f (below y.1)))) + lg v e y = ρ₀ := by sorry
