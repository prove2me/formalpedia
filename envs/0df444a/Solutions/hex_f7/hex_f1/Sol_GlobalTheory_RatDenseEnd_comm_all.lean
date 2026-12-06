-- Prove2me | solution 1 for GlobalTheory.RatDenseEnd.comm_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:35:33.238217+00:00
-- url     : https://prove2.me/submissions/1e50148c-27d7-430f-a040-5ed77dd31d34

import Mathlib
import Definitions.hex_22.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeTie
import Definitions.hex_cf.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MvPolynomialClearDenominatorsEval
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CmTypeRestrictRealSubfieldInfinitePlaceBijective
import Definitions.hex_68.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexLevelSelfDualStabilizerEqProdLocal
import Definitions.hex_72.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfVanishSkewHermitianStatement
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CayleyTransformSkewMemUnitaryGroupStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutesAllOfCommutesRationalUnitaryPoints
import Theorems.hex_e0.hex_92.Thm_GlobalTheory_RatDenseEnd_blockAct_univ
import Theorems.hex_2c.hex_91.Thm_GlobalTheory_RatDenseEnd_lin_map_eval
import Theorems.hex_ae.hex_81.Thm_GlobalTheory_RatDenseEnd_ratDense
import Theorems.hex_f0.hex_7e.Thm_GlobalTheory_RatDenseEnd_ratOfUJ
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false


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
open NumberField Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RatDenseEnd
theorem solution : ∀ (D : D7) (V : Formalism.BasicNotions.TH.HSp D) (tauL : D.what₂.Tau → (D.host.E →+* D.what₂.LL)),
    (∀ τ, D.what₂.embLL.comp (tauL τ) = Formalism.BasicNotions.TH.tauE D τ) →
    ∀ (lam : D.what₂.Tau → DomWeight V.rank) (g : Module.End D.what₂.LL (VV D.what₂.LL lam)),
    (∀ (γ : GQ V) (γE : GL (Fin V.rank) D.host.E), Bridge.IsRatMat V γ γE →
      ∀ v, g (rhoVr tauL lam γE v) = rhoVr tauL lam γE (g v)) →
    ∀ (h : D.what₂.Tau → GL (Fin V.rank) D.what₂.LL) v, g (rhoK lam h v) = rhoK lam h (g v) := by
  intro D V tauL htau lam g hg h v
  classical
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  have hgv : ∀ w : VV D.what₂.LL lam, g w = g' (w : Pol D.what₂.LL D.what₂.Tau V.rank) := fun w => by
    rw [← hg']; rfl
  obtain ⟨Uv, hUv⟩ := blockAct_univ (v : Pol D.what₂.LL D.what₂.Tau V.rank)
  obtain ⟨Ug, hUg⟩ := blockAct_univ ((g v : VV D.what₂.LL lam) : Pol D.what₂.LL D.what₂.Tau V.rank)
  let ℓ : (D.what₂.Tau × Fin V.rank × Fin V.rank →₀ ℕ) → Pol D.what₂.LL D.what₂.Tau V.rank →ₗ[D.what₂.LL] D.what₂.LL :=
    fun μ => (MvPolynomial.lcoeff D.what₂.LL μ).comp ((VV D.what₂.LL lam).subtype.comp g')
  let R : (D.what₂.Tau × Fin V.rank × Fin V.rank →₀ ℕ) → MvPolynomial (D.what₂.Tau × Fin V.rank × Fin V.rank) D.what₂.LL :=
    fun μ => (∑ m ∈ Uv.support, Uv.coeff m * MvPolynomial.C (ℓ μ (MvPolynomial.monomial m 1))) - Ug.coeff μ
  have hR : ∀ μ (M : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL),
      MvPolynomial.eval (fun p => M p.1 p.2.1 p.2.2) (R μ) =
        ((g' (Formalism.GradedWeylDivisibility.blockAct D.what₂.LL M (v : Pol D.what₂.LL D.what₂.Tau V.rank)) : VV D.what₂.LL lam) :
          Pol D.what₂.LL D.what₂.Tau V.rank).coeff μ -
        (Formalism.GradedWeylDivisibility.blockAct D.what₂.LL M ((g v : VV D.what₂.LL lam) : Pol D.what₂.LL D.what₂.Tau V.rank)).coeff μ := by
    intro μ M
    simp only [R, map_sub]
    rw [← lin_map_eval, ← hUv M, hUg M, MvPolynomial.coeff_map]
    rfl
  have hrho : ∀ (k : D.what₂.Tau → GL (Fin V.rank) D.what₂.LL) (w : VV D.what₂.LL lam),
      ((rhoK lam k w : VV D.what₂.LL lam) : Pol D.what₂.LL D.what₂.Tau V.rank) =
        detTwK lam k • trAct k (w : Pol D.what₂.LL D.what₂.Tau V.rank) := fun k w => rfl
  have hgrho : ∀ k : D.what₂.Tau → GL (Fin V.rank) D.what₂.LL,
      ((g (rhoK lam k v) : VV D.what₂.LL lam) : Pol D.what₂.LL D.what₂.Tau V.rank) =
        detTwK lam k • ((g' (trAct k (v : Pol D.what₂.LL D.what₂.Tau V.rank)) : VV D.what₂.LL lam) :
          Pol D.what₂.LL D.what₂.Tau V.rank) := by
    intro k
    rw [hgv, hrho, map_smul]
    rfl
  have hdet : ∀ k : D.what₂.Tau → GL (Fin V.rank) D.what₂.LL, detTwK lam k ≠ 0 := by
    intro k
    simp only [detTwK, detPow]
    exact Finset.prod_ne_zero_iff.2 fun τ _ => Units.ne_zero _
  have hvan : ∀ μ, R μ = 0 := by
    intro μ
    apply MvPolynomial.map_injective D.what₂.embLL D.what₂.embLL.injective
    rw [map_zero]
    apply ratDense D V
    intro γE hγE
    obtain ⟨γ, hγ⟩ := ratOfUJ V γE⁻¹ (inv_mem hγE)
    have hc := hg γ γE⁻¹ hγ v
    set k := (invTrK (embGL tauL γE⁻¹) : D.what₂.Tau → GL (Fin V.rank) D.what₂.LL) with hkdef
    change g (rhoK lam k v) = rhoK lam k (g v) at hc
    have hk : ∀ τ, Matrix.transpose ((k τ : GL (Fin V.rank) D.what₂.LL) : Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL) =
        (γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E).map (tauL τ) := by
      intro τ
      show Matrix.transpose (Matrix.transpose (((Formalism.UG.bc (tauL τ) γE⁻¹)⁻¹ : GL (Fin V.rank) D.what₂.LL) : Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL)) = _
      rw [Matrix.transpose_transpose, ← map_inv, inv_inv]
      rfl
    have h2 := congrArg (fun w : VV D.what₂.LL lam => (w : Pol D.what₂.LL D.what₂.Tau V.rank).coeff μ) hc
    simp only [hgrho, hrho, MvPolynomial.coeff_smul, smul_eq_mul] at h2
    have h3 := hR μ (fun τ => Matrix.transpose ((k τ : GL (Fin V.rank) D.what₂.LL) : Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL))
    have ht : Formalism.GradedWeylDivisibility.blockAct D.what₂.LL
        (fun τ => Matrix.transpose ((k τ : GL (Fin V.rank) D.what₂.LL) : Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL)) = trAct k := rfl
    rw [ht, mul_left_cancel₀ (hdet k) h2, sub_self] at h3
    have hp : (fun p : D.what₂.Tau × Fin V.rank × Fin V.rank =>
        Matrix.transpose ((k p.1 : GL (Fin V.rank) D.what₂.LL) : Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL) p.2.1 p.2.2) =
        fun p => tauL p.1 ((γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2) := by
      funext p; rw [hk]; rfl
    rw [hp] at h3
    have hmap : (fun p : D.what₂.Tau × Fin V.rank × Fin V.rank =>
        Formalism.BasicNotions.TH.tauE D p.1 ((γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2)) =
        D.what₂.embLL ∘ fun p => tauL p.1 ((γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2) := by
      funext p; rw [← htau]; rfl
    rw [hmap, MvPolynomial.eval_map]
    have := MvPolynomial.eval₂_comp_left D.what₂.embLL (RingHom.id D.what₂.LL)
      (fun p : D.what₂.Tau × Fin V.rank × Fin V.rank => tauL p.1 ((γE : Matrix (Fin V.rank) (Fin V.rank) D.host.E) p.2.1 p.2.2)) (R μ)
    rw [RingHom.comp_id] at this
    rw [← this]
    change D.what₂.embLL (MvPolynomial.eval _ (R μ)) = 0
    rw [h3, map_zero]
  apply Subtype.ext
  rw [hgrho, hrho]
  congr 1
  ext μ
  have := hR μ (fun τ => Matrix.transpose ((h τ : GL (Fin V.rank) D.what₂.LL) : Matrix (Fin V.rank) (Fin V.rank) D.what₂.LL))
  rw [hvan μ, map_zero] at this
  exact sub_eq_zero.1 this.symm
