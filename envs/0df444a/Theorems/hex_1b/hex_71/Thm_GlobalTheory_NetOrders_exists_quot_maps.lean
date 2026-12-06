-- Prove2me | Theorems.hex_1b.hex_71.Thm_GlobalTheory_NetOrders_exists_quot_maps
-- name    : GlobalTheory.NetOrders.exists_quot_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:13:50.862585+00:00
-- url     : https://prove2.me/theorems/1b716252-16f3-527e-84b1-e31be23916aa
-- title:
--   Net Orders: exists quot maps
-- statement:
--   The Net Orders construction uses the exists quot maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdersAuxiliaryFormAtPrimesEqFunctionField.lean#L26-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdersAuxiliaryFormAtPrimesEqFunctionField.lean#L26-L74

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Definitions.hex_cf.hex_69.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocalUnitReduction_IsUnitMkOfForallPrime
import Definitions.hex_e3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAE
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_2c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPoints
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrdersStatement
import Definitions.hex_e8.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEquivCoverPointsPlacesBaseChangeStatement
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsGaussRingMapToCompletionStatement
import Definitions.hex_02.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ComponentRingAwayGenericSectionQuotientStatement
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdersAuxiliaryFormAtPrimesEqFunctionField
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.NetOrders

theorem GlobalTheory.NetOrders.exists_quot_maps {K' Fr : Type} [Field K'] [CommRing Fr] [Algebra K' Fr] (J : Ideal Fr)
    {ι : Type} [Fintype ι] {R : ι → Type} [∀ c, CommRing (R c)] [∀ c, Algebra K' (R c)]
    (φ : ∀ c, Fr →ₐ[K'] R c) (hinj : ∀ f : Fr, (∀ c, φ c f = 0) → f = 0)
    (hone : ∀ Q : Ideal Fr, Q.IsPrime → J ≤ Q → ∀ c c', RingHom.ker (φ c) ≤ Q →
      RingHom.ker (φ c') ≤ Q → c = c')
    (hloc : ∀ c (r : R c), ∃ a p : Fr,
      (∀ Q : Ideal Fr, Q.IsPrime → J ≤ Q → RingHom.ker (φ c) ≤ Q → p ∉ Q) ∧ φ c p * r = φ c a)
    {S : ι → Type} [∀ c, CommRing (S c)] [∀ c, Algebra K' (S c)] (χ : ∀ c, R c →ₐ[K'] S c)
    (hs : ∀ c, Function.Surjective (χ c)) (hk : ∀ c, RingHom.ker (χ c) = Ideal.map (φ c) J) :
    ∃ Ψ : ∀ c, (Fr ⧸ J) →ₐ[K'] S c, (∀ c x, Ψ c (Ideal.Quotient.mk J x) = χ c (φ c x)) ∧
      (∀ c, Function.Surjective (Ψ c)) ∧ (∀ a, (∀ c, Ψ c a = 0) → a = 0) ∧
      ∀ c c', c ≠ c' → ∃ a, Ψ c a = 0 ∧ Ψ c' a = 1 := by sorry
