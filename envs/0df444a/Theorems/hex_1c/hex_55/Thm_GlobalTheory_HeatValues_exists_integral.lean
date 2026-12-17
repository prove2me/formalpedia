-- Prove2me | Theorems.hex_1c.hex_55.Thm_GlobalTheory_HeatValues_exists_integral
-- name    : GlobalTheory.HeatValues.exists_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:14:13.065025+00:00
-- url     : https://prove2.me/theorems/1c55e119-1416-5f18-95b4-0719a325e946
-- title:
--   Heat Values: exists integral
-- statement:
--   The Heat Values construction uses the exists integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorValuesOfSectionsCompleteLocalRing.lean#L125-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorValuesOfSectionsCompleteLocalRing.lean#L125-L145

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RigidForFan
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_a1.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorActsOnFourierTermsStatement
import Definitions.hex_a8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorValueAtPointEqRingOperatorStatement
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratingFramesComplete
import Definitions.hex_26.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesGeneratingAtPoint
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_a9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffDmonOfProdLinear
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LogDerivativePrincipalPolarisationIndependent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionTranslateTorus
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeatOperatorValuesOfSectionsCompleteLocalRing
import Theorems.hex_04.hex_ef.Thm_GlobalTheory_FormalGeneric_exists_integral
import Theorems.hex_c1.hex_53.Thm_GlobalTheory_RatioExt_exists_integral
import Theorems.hex_04.hex_02.Thm_GlobalTheory_RayFieldCompare_exists_integral
import Theorems.hex_f4.hex_2f.Thm_GlobalTheory_UU_ExpTotal_exists_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatValues

theorem GlobalTheory.HeatValues.exists_integral {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (U : Unif I D A G) (k : ℕ) (hk : 1 ≤ k) (σ : H0 U.LG.L k) :
    ∃ (r₀ : R) (σ₀ : H0 U.LG.L k) (f₀ : ∀ α, D.toPre.SecB k α) (F : Fam D.toPre (FractionRing R) k),
      r₀ ≠ 0 ∧ DVR.SecIsMul G.hom r₀ σ₀ σ ∧ (∀ e, U.ExpandsAt e k σ₀ f₀) ∧
      ∀ α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε k) (F.s α)
        (D.toPre.famφB α) (DegPre.famε k) (f₀ α) (DegPre.prB D.toPre (FractionRing R)).left
        (scal (DegPre.BF D.toPre (FractionRing R)).hom r₀) := by sorry
