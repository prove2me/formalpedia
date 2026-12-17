-- Prove2me | Theorems.hex_00.hex_37.Thm_GlobalTheory_HeatValues_core
-- name    : GlobalTheory.HeatValues.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:10:06.395242+00:00
-- url     : https://prove2.me/theorems/00375a18-354b-57f1-ae97-54cb6233f563
-- title:
--   Heat Values: core
-- statement:
--   The Heat Values construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorValuesOfSectionsCompleteLocalRing.lean#L188-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeatOperatorValuesOfSectionsCompleteLocalRing.lean#L188-L340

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
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_bf.Thm_GlobalTheory_ConstTerm_core
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_12.hex_8f.Thm_GlobalTheory_FamSiegel_core
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_JetSer_IntTrans_core
import Theorems.hex_3c.hex_d8.Thm_GlobalTheory_MinkWeylReal_core
import Theorems.hex_9e.hex_4f.Thm_GlobalTheory_SS_Dil_core
import Theorems.hex_23.hex_00.Thm_GlobalTheory_SS_FrobTorsion_core
import Theorems.hex_9b.hex_76.Thm_GlobalTheory_SS_LinCore_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_06.hex_ea.Thm_GlobalTheory_TorsFrameInt_core
import Theorems.hex_35.hex_be.Thm_GlobalTheory_UT_MixedConv_core
import Theorems.hex_d4.hex_4f.Thm_GlobalTheory_UU_SpecialPairing_core
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_UU_SymSec_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_ZH_MulExtend_core
import Theorems.hex_c7.hex_1d.Thm_GlobalTheory_ZM_SymmCommutant_core
import Theorems.hex_9f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_core
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.HeatValues.core {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Algebra ℚ R] (D : DegData R (maximalIdeal R))
    {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
    (U : Unif (maximalIdeal R) D A G) (NL : LB G.left) (hN : U.LG.L = NL)
    (O : Type) [CommRing O] [StarRing O] [Module O D.toPre.X] (oD : D.toPre.OAct O) (Y : Ray oD)
    (n : ℕ) (vH : Module.Basis (Fin n) R (TanM (𝟙 (Sp R)) Y.H)) (dd : Fin n → Fld Y.H.left)
    (hinv : ∀ a, IsInv Y.H (vH a) (dd a)) (Dr : Derivation ℤ R R)
    (h : Heat Y.H Y.q.left D.toPre.P.L dd ⇑Dr) (hbasic : IsBasic Y h) (hdef : HasDefect Y h (fun _ _ _ => 0))
    (i0 : h.J) (Ω : Type) [CommRing Ω] [IsDomain Ω] [IsLocalRing Ω] (φ : R →+* Ω)
    (x : Sp Ω ⟶ Y.H.left) (x' : Sp Ω ⟶ G.left) (δ : Fin n → Derivation ℤ Ω Ω)
    (hcompl : IsAdicComplete ((maximalIdeal R).map φ) Ω) (hx : x ≫ Y.H.hom = spMap φ)
    (hx' : x' ≫ G.hom = spMap φ) (hδφ : ∀ a r, δ a (φ r) = 0)
    (hδ : ∀ a O f, ⊤ ≤ x ⁻¹ᵁ O → valR x O (dd a O f) = δ a (valR x O f))
    (hpx : GlobalTheory.FormalPoint.IsPointOf U.toUnifPre (Y.Φ (Over.mk (spMap φ)) (Over.homMk x hx))
      (Over.homMk x' hx'))
    (dΩ : Derivation ℤ Ω Ω) (hW : ⊤ ≤ x ⁻¹ᵁ h.W i0)
    (hd : ∀ O f, O ≤ h.W i0 → ⊤ ≤ x ⁻¹ᵁ O → valR x O (h.d i0 O f) = dΩ (valR x O f))
    (g : GlobalTheory.RayEv.Transport.Frame NL (x' ≫ 𝟙 G.left)) (hg : g.IsGen) :
    ∃ (e : Ωˣ), ∀ (k : ℕ), 1 ≤ k → ∀ (σ : SecM (𝟙 G.left) NL k) (ω : Ω), IsValue (𝟙 _) NL x' g k σ ω →
      ∃ (r : R) (σ' : SecM (𝟙 G.left) NL k) (ω' : Ω), r ≠ 0 ∧ IsValue (𝟙 _) NL x' g k σ' ω' ∧
        ω' = φ r * ((e : Ω) ^ k * ringOp ⇑dΩ (fun a => ⇑(δ a)) (φ.mapMatrix h.Θ) (fun a => φ (h.u a))
          (valR x _ (h.p i0)) (valR x _ (h.p' i0)) k (((e⁻¹ : Ωˣ) : Ω) ^ k * ω)) := by sorry
