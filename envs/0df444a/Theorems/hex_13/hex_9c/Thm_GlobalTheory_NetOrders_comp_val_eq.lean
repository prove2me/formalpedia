-- Prove2me | Theorems.hex_13.hex_9c.Thm_GlobalTheory_NetOrders_comp_val_eq
-- name    : GlobalTheory.NetOrders.comp_val_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:59.252476+00:00
-- url     : https://prove2.me/theorems/139c06ba-a0f2-5eea-af9c-83547ce1b2f9
-- title:
--   Net Orders: comp val eq
-- statement:
--   The Net Orders construction uses the comp val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdersAuxiliaryFormAtPrimesEqFunctionField.lean#L188-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OrdersAuxiliaryFormAtPrimesEqFunctionField.lean#L188-L255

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
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.NetOrders.comp_val_eq {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X}
    {hM : IntAtExt X E} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF}
    {la : HeightOneSpectrum (𝓞 B.KO)} {ζ : PtsG G la} {y : E.Pt' la} (h : SecPt ζ y)
    {ι : Type} (Ω : ι → Type) [∀ c, Field (Ω c)] [∀ c, Algebra B.KO (Ω c)]
    (gF : ∀ c, (xplus X E hM).Forms →ₐ[B.KO] Ω c)
    (hsplit : ∀ (c : ι) (u : WeightFamilies.Wt D j) (F : B.Cusp j u), ∃ g : B.Cusp j u,
      gF c ((xplus X E hM).inc u g) = gF c ((xplus X E hM).inc u F) ∧
      ∀ c', c' ≠ c → gF c' ((xplus X E hM).inc u g) = 0)
    (c : ι) (hB : CurveLoc.BirAt (xplus X E hM) G.N G.w (gF c)) (k0 : Fin G.N)
    (hk0 : gF c ((xplus X E hM).inc wL (G.w k0)) ≠ 0)
    (W : AddValuation (Ω c) (WithTop ℤ)) (κ : WithTop ℤ) (hκ : κ ≠ ⊤)
    (hW : ∀ (m : ℕ) (F : (xplus X E hM).Forms)
      (hF : Formalism.MainNotions.Gaps.EtaleWeightGaps.emb (xplus X E hM) la G.N F ∈ Vw (xplus X E hM) la G.N (addL (wt0 D j) wL m)),
      ord (unifO (xplus X E hM) la G.N) ζ
        (toOsK (xplus X E hM) la G.w (CurveLoc.fr0 (xplus X E hM) la G.N G.w m F hF)) = W (gF c F) + m • κ)
    (Z : ι) (v : AddValuation (Ω Z) (WithTop ℤ)) (s : WeightFamilies.Wt D j → ℤ)
    (hv : ∀ (u : WeightFamilies.Wt D j) (F : B.Cusp j u),
      (gF Z ((xplus X E hM).inc u F) = 0 → h.ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.emb (xplus X E hM) la G.N (X.inc u F)) = 0) ∧
      (gF Z ((xplus X E hM).inc u F) ≠ 0 → h.ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.emb (xplus X E hM) la G.N (X.inc u F)) ≠ 0 ∧
        vV h.T.V (h.ev (Formalism.MainNotions.Gaps.EtaleWeightGaps.emb (xplus X E hM) la G.N (X.inc u F))) =
          WithTop.untopD 0 (v (gF Z ((xplus X E hM).inc u F))) + s u)) :
    (⟨Z, v⟩ : Σ c, AddValuation (Ω c) (WithTop ℤ)) = ⟨c, W⟩ := by sorry
