-- Prove2me | solution 1 for GlobalTheory.KerT.RatLaw.jetOp_pull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:10:43.84149+00:00
-- url     : https://prove2.me/submissions/d8f49aac-3b42-451d-b3d4-c15033337503

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
import Definitions.hex_da.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdLatGmap
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetOpIdentityOfEntire
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_fa.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrdDetConjFinite
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetStepEqZeroExample
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmoothStatement
import Definitions.hex_32.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_JetCCompSubstStatement
import Definitions.hex_04.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeckeCharProductFormulaNormOneStatement
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TameCharacterValuesEqHeckeCharLocalValuesStatement
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalCharEqHeckeCharLocalComponentOfValuesStatement
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Theorems.hex_4e.hex_3a.Thm_Formalism_L2_Ker_jetOp_coe
import Theorems.hex_57.hex_58.Thm_GlobalTheory_JetDeg_VV_hom
import Theorems.hex_f1.hex_4a.Thm_GlobalTheory_JetIdentity_map_desc
import Theorems.hex_07.hex_80.Thm_GlobalTheory_KerT_RatLaw_coe_rho
import Theorems.hex_10.hex_a3.Thm_GlobalTheory_KerT_RatLaw_det_matAt
import Theorems.hex_6b.hex_2c.Thm_GlobalTheory_KerT_RatLaw_jetMap_congr
import Theorems.hex_c9.hex_aa.Thm_GlobalTheory_KerT_RatLaw_jetMap_subst
import Theorems.hex_2e.hex_e8.Thm_GlobalTheory_KerT_RatLaw_map_blockAct
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_KerT_RatLaw_map_jetMap
import Theorems.hex_51.hex_89.Thm_GlobalTheory_KerT_RatLaw_scal_pull
import Theorems.hex_a0.hex_de.Thm_GlobalTheory_T_jetC_constr_aeval_monomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions Formalism.L2.Th1.H GlobalTheory.ThetaMove GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree
noncomputable section
namespace GlobalTheory.JetIdentity
open MvPolynomial
section Lin
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
omit [Fintype ι]
end Lin
end GlobalTheory.JetIdentity
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
namespace GlobalTheory.KerT.RatLaw
section Jet
open MvPolynomial
variable {X : Fields} {a b : ℕ}
theorem jetMap_pull (A : Amb X) (n : X.Tau → ℕ) (f : Sp X.E a ≃ₗ[X.E] Sp X.E a) (f' : Sp X.E b ≃ₗ[X.E] Sp X.E b)
    (G : VCx X.Tau a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G) (Q : Pol X.K X.Tau a) :
    jetMap (jetC A.cD fun z => G (A.pullV a b f f' z)) n (map A.σ₀ Q) =
      A.σ₀ (∏ τ, X.emb τ ((LinearEquiv.det f : X.Eˣ) : X.E) ^ n τ) •
        Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => (matAt f'.symm τ).map A.σ₀)
          (jetMap (jetC A.cD G) n (map A.σ₀ (Formalism.GradedWeylDivisibility.blockAct X.K (matAt f) Q))) := by
  have ch := GlobalTheory.T.jetC_constr_aeval_monomial X.Tau a b A.cD G (fun τ => (matAt f τ).map A.σ₀) (fun τ => (matAt f'.symm τ).map A.σ₀) hG
  have e0 : (fun z => G (A.pullV a b f f' z)) = fun z : VCx X.Tau a b => G fun τ i j => ∑ k : Fin b, ∑ l : Fin a,
      (matAt f'.symm τ).map A.σ₀ i k * z τ k l * (matAt f τ).map A.σ₀ l j := by
    funext z
    refine congrArg G (funext fun τ => funext fun i => funext fun j => ?_)
    simp only [Amb.pullV, matAt, Matrix.map_apply, LinearMap.toMatrix'_apply, Fields.embC, RingHom.comp_apply, LinearEquiv.coe_coe]
  have e1 := jetMap_subst (J := jetC A.cD G) (fun τ => (matAt f τ).map A.σ₀) (fun τ => (matAt f'.symm τ).map A.σ₀) ch n
    (map A.σ₀ Q)
  rw [e0, e1, map_blockAct, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [← det_matAt, map_pow, RingHom.map_det]
  rfl
end Jet
end GlobalTheory.KerT.RatLaw
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.RatLaw
open MvPolynomial
variable {X : Fields} {a b : ℕ}
theorem solution (A : Amb X) (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
    (hV : JetInVV X.K lam lam' n) (γ : UF X.E a) (γ' : UF X.E b) (G : VCx X.Tau a b → ℂ) (hG : ∀ k : ℕ, ContDiff ℂ k G)
    (u₁ u₂ : ℂ) (r : X.K) (hu : u₁ = A.σ₀ r * u₂)
    (h₁ : ∀ m : DVar X.Tau a b →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu lam n τ) →
      ∃ k : X.K, A.σ₀ k = u₁ * jetC A.cD (fun z => G (A.pullV a b γ.1 γ'.1 z)) m)
    (h₂ : ∀ m : DVar X.Tau a b →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu lam n τ) →
      ∃ k : X.K, A.σ₀ k = u₂ * jetC A.cD G m) :
    jetOp lam lam' (fun m => desc A.σ₀ (u₁ * jetC A.cD (fun z => G (A.pullV a b γ.1 γ'.1 z)) m)) n =
      (r * (∏ τ, X.emb τ ((LinearEquiv.det γ.1 : X.Eˣ) : X.E) ^ ((n τ : ℤ) - (lam τ).detShift)) *
          ∏ τ, X.emb τ ((LinearEquiv.det γ'.1 : X.Eˣ) : X.E) ^ (lam' τ).detShift) •
        (rhoVr X.emb lam' (ufGL X.E b γ') ∘ₗ jetOp lam lam' (fun m => desc A.σ₀ (u₂ * jetC A.cD G m)) n ∘ₗ
          rhoVr X.emb lam (ufGL X.E a γ⁻¹)) := by
  refine LinearMap.ext fun P => Subtype.ext (map_injective A.σ₀ A.σ₀.injective ?_)
  have hom : ∀ (Q : VV X.K lam) τ, IsWeightedHomogeneous (GlobalTheory.JetDeg.posW a τ) (map A.σ₀ (Q : Pol X.K X.Tau a))
      (∑ i, (lam τ).natW i) := fun Q τ d hd => GlobalTheory.JetDeg.VV_hom lam τ Q.2 fun h0 => hd (by rw [coeff_map, h0, map_zero])
  have sm : ∀ {c : ℕ} (k : X.K) (Q : Pol X.K X.Tau c), map A.σ₀ (k • Q) = A.σ₀ k • map A.σ₀ Q := fun k Q => by
    rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
  have js : ∀ (u : ℂ) (J : (DVar X.Tau a b →₀ ℕ) → ℂ),
      (∀ m : DVar X.Tau a b →₀ ℕ, (∀ τ, (GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degAt m τ : ℤ) = GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree.degNu lam n τ) →
        ∃ k : X.K, A.σ₀ k = u * J m) → ∀ Q : VV X.K lam,
      map A.σ₀ (jetOp lam lam' (fun m => desc A.σ₀ (u * J m)) n Q : Pol X.K X.Tau b) =
        u • jetMap J n (map A.σ₀ (Q : Pol X.K X.Tau a)) := fun u J h Q => by
    rw [jetOp_coe _ _ _ hV, map_jetMap, jetMap_congr lam n _ (fun m => u * J m) (fun m hm => GlobalTheory.JetIdentity.map_desc _ (h m hm)) (hom Q)]
    exact LinearMap.congr_fun (GlobalTheory.JetIdentity.jetLin_smul u J) _
  have e2 : LinearEquiv.det (γ⁻¹).1 = (LinearEquiv.det γ.1)⁻¹ := by rw [Subgroup.coe_inv, map_inv]
  have e3 : (γ⁻¹).1.symm = γ.1 := rfl
  rw [LinearMap.smul_apply, Submodule.coe_smul, LinearMap.comp_apply, LinearMap.comp_apply, coe_rho, smul_smul, sm, _root_.GlobalTheory.KerT.RatLaw.map_blockAct,
    js _ _ h₁, js _ _ h₂, jetMap_pull A n _ _ G hG, coe_rho, sm, e2, e3, LinearMap.map_smul, map_smul, map_smul, smul_smul,
    smul_smul, smul_smul, hu, mul_right_comm, ← map_mul, mul_right_comm (A.σ₀ _), ← map_mul, scal_pull]
