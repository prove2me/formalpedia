-- Prove2me | Theorems.hex_0c.hex_eb.Thm_GlobalTheory_LiftClassSumPrinc_sum_eq_classSum
-- name    : GlobalTheory.LiftClassSumPrinc.sum_eq_classSum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:03:43.502032+00:00
-- url     : https://prove2.me/theorems/0ceb92bc-a4d5-544a-b111-ede4f95c4149
-- title:
--   Lift Class Sum Princ: sum eq class Sum
-- statement:
--   The Lift Class Sum Princ construction uses the sum eq class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftEqMultiplePrincipalLevelClassSum.lean#L88-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftEqMultiplePrincipalLevelClassSum.lean#L88-L111

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThFEqIntegral
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEqClassSumThetaKernelsLowestKType
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVectorStatement
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_9e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorTorusAction
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftEqMultiplePrincipalLevelClassSum
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_3e.hex_76.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_MW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d4.hex_fd.Thm_Formalism_FourierDecayAlt_P_WittOrthonormalBasis_onb
import Theorems.hex_2c.hex_f6.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_sg0
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_9e.hex_cd.Thm_Formalism_MainNotions_OrbitPlaces_classSum
import Theorems.hex_6f.hex_19.Thm_GlobalTheory_DefLift_AllPlus_cart
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_1c.hex_1d.Thm_GlobalTheory_HeckeParts_LocRep_fin
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_39.hex_d7.Thm_PI_Residue_classSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LiftClassSumPrinc
open GlobalTheory.ConjTwist GlobalTheory.FlatVecSum

theorem GlobalTheory.LiftClassSumPrinc.sum_eq_classSum {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (j : Fin D.R.m) (t : T0)
    {B : Base (Vc D j) (Wc D j)} (hB : BaseOf R j B) (ψ : Twist D Circle) {c0 : ℂ} (hc0 : c0 ≠ 0) {z' : GA D (Vc D j)}
    (hz' : z' ∈ GfC (Vc D j)) (hzc : Formalism.IndefR.FWT.fin (Vc D j) z' ∈ Subgroup.center (Bridge.Gf (Vc D j)))
    (hflat : c0 • R.ωP j t (z', 1) (R.vP j t) = (princ B).vecFlat ψ)
    {χS χT : (AE D)ˣ →* Circle} (hom : IsWeilDatumO R.ψ (Vc D j) (Wc D j) χS χT (R.ωP j t)) (hθ : IsInfFam R.θ)
    (hv : IsThetaFunO R.ψ (Vc D j) (Wc D j) (R.vP j t)) {m : ℕ} (h₀ : Fin m → GA D (Vc D j))
    (J : Subgroup (Bridge.Gf (Vc D j))) (hrel : ((princ B).levJ ψ).relIndex J = 1) (Ef : Bridge.Gf (Vc D j) → (R.cV j).W)
    (u : ∀ ρ, lowT (R.MW j (sg0 D A)) ρ) (g : GA D (Wc D j)) :
    ∑ k, ((((princ B).levJ ψ).relIndex J : ℕ) : ℂ)⁻¹ *
        ((Nat.card (Bridge.stab (Bridge.ratF (Vc D j)) ((princ B).levJ ψ) (Formalism.IndefR.FWT.fin (Vc D j) (h₀ k * z'))) : ℕ) : ℂ)⁻¹ *
        thetaKO (R.ωP j t) (h₀ k * z') g
          ((pureTensorO R.ψ R.θ (Vc D j) (Wc D j) (fun _ => 1) (cart (R.MW j (sg0 D A))) (R.BV j) (onb (R.MW j (sg0 D A)))
            (R.vP j t) ∘ₗ R.ioP j (PiTensorProduct.tprod ℂ u)) (Ef (Formalism.IndefR.FWT.fin (Vc D j) (h₀ k * z')))) =
      (c0⁻¹ • (princ B).classSum (R.ωP j t) ψ h₀
        (fun h => R.ioP j (PiTensorProduct.tprod ℂ u) (Ef (h * Formalism.IndefR.FWT.fin (Vc D j) z')))) g := by sorry
