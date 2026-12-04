-- Prove2me | solution 1 for GlobalTheory.SmoothRep.rep_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:28:07.618011+00:00
-- url     : https://prove2.me/submissions/a0bfd5ac-ad4e-4ba4-8353-244a2b67f8e8

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_8a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegrableRep
import Definitions.hex_7b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAutomorphicHasRepresentative
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Definitions.hex_2e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NcardRationalPointsTranslatedCompactLePowStatement
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_bd.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentativeParametricIntegralContinuousFamilyStatement
import Definitions.hex_4c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousRepresentativeAverageStatement
import Definitions.hex_39.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFixedAverageApproxOfSubgroupFixedStatement
import Definitions.hex_20.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvaluationExtensionClosureRepresentativesStatement
import Definitions.hex_e1.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSumIntegralCubeDerivativesStatement
import Definitions.hex_38.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAlongCurveProductsStableStatement
import Definitions.hex_6e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainL2BoundStatement
import Definitions.hex_bd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorAutomorphicDerivatives
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmoothRep
open MeasureTheory GlobalTheory.LocRep
open scoped ContDiff Pointwise
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {ι : K → G → ℂ}
  {ρ : G →* (K →L[ℂ] K)}
omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [μ.IsHaarMeasure] [CompleteSpace K]
namespace GlobalTheory.SmoothRep
theorem _root_.solution [μ.IsMulRightInvariant] (htr : ∀ g v, ι (ρ g v) =ᵐ[μ] fun x => ι v (x * g)) {v : K} {φ : G → ℂ}
    (h : ι v =ᵐ[μ] φ) (g : G) : ι (ρ g v) =ᵐ[μ] fun x => φ (x * g) :=
  (htr g v).trans ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae h)
end GlobalTheory.SmoothRep
