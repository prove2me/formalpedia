-- Prove2me | solution 1 for GlobalTheory.AdTh.Fock.pureTensorO_zero_eq_thP
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:38:04.441532+00:00
-- url     : https://prove2.me/submissions/b324baf8-5746-4921-9b83-e1e0f01fecd3

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_db.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnnihilationCreationPeriodCoordinates
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockPolynomialVectorOriginEqPolyDeriv
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_72.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxOfIsONFr
import Definitions.hex_62.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiHalfSymplecticOrthonormalFrameStatement
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_3e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPureTensorAtOriginEqThetaSeries
import Theorems.hex_4f.hex_70.Thm_GlobalTheory_AdTh_Fock_aeval_scale
import Theorems.hex_68.hex_ff.Thm_GlobalTheory_AdTh_Fock_crea_eq
import Theorems.hex_89.hex_c1.Thm_GlobalTheory_AdTh_Fock_norm_embedding_hostFormConstant_eq
import Theorems.hex_19.hex_3b.Thm_GlobalTheory_AdTh_Fock_zOf_unitMap
import Theorems.hex_6f.hex_d0.Thm_GlobalTheory_AdTh_RealCoord_zOf_coordinates
import Theorems.hex_fc.hex_21.Thm_GlobalTheory_AdTh_hx_of_isONFr
import Theorems.hex_df.hex_2a.Thm_GlobalTheory_AdTh_thA_heis_entire_linear_injective
import Theorems.hex_9f.hex_4f.Thm_GlobalTheory_Ker_CreOp_foldr_creation_zero
import Theorems.hex_29.hex_30.Thm_GlobalTheory_Ker_FockOrigin_polyDeriv_aeval_monomial
import Theorems.hex_c6.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_contDiff_of_diff
import Theorems.hex_c5.hex_0f.Thm_ReciprocityTheory_ChartRestriction_G_I2_ct_iter_eq_itD_ofFn
import Theorems.hex_f8.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_add
import Theorems.hex_5b.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.Fock
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.Ker (gaussR)
variable {D : D7} {θ : InfFam D} {r g : ℕ}

theorem solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (V W : HSp D) (r g : ℕ) (hr : W.rank = r) (X : Data D.host.E r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r), IsStdChar D ψ (-1) → IsInfFam θ → V.gram = 1 → Even V.rank → IsMod W hr X → IsSympl X bas → ∀ (q0 : ℕ) (hq : X.p0 + q0 = r) (x : Frame X.Ψ r) (s : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (BW : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ) (vr : Harm.Var X.Ψ q0 X.p0 (Fin V.rank) ≃ FVar D W.rank V.rank), IsONFr X x → IsInvOf W hr X x s → IsBasOf W hr X hq x BW → IsVarOf V W X q0 vr → ∀ (f : WO V W → ℂ) (φ : TF V.rank g), IsThetaFunO ψ V W f → Reads θ V W hr X bas idx f φ x → ∀ (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin V.rank)) (d : ℕ), P.IsHomogeneous d → pureTensorO ψ θ V W (fun _ => 1) s (fun _ => 1) BW f (MvPolynomial.rename vr P) 0 = ((Real.sqrt (2 * Real.pi * Formalism.L2.Pj.xiR D) : ℝ) : ℂ)⁻¹ ^ d * thP X hq bas idx φ P x := by
  intro D ψ θ V W r g hr X bas idx hψ hθ hV hn hM hS q0 hq x s BW vr hx0 hs hB hv G φ _ hR P d hP
  have hd : x ∈ X.dom := (GlobalTheory.AdTh.hx_of_isONFr _ r g V.rank X bas idx hS hn x hx0).1
  have hΘ := (GlobalTheory.AdTh.thA_heis_entire_linear_injective _ r g V.rank X bas idx hS hn x hd φ hR.1).2.1
  set Θ := thA X bas idx φ x with hΘ0
  set c₀ : ℂ := ((Real.sqrt (2 * Real.pi * Formalism.L2.Pj.xiR D) : ℝ) : ℂ)⁻¹ with hc₀
  let c : FVar D W.rank V.rank → ℂ := fun _ => c₀
  let u : FVar D W.rank V.rank → Fin V.rank → Fin g → ℂ := fun v => letterDir X hq idx (vr.symm v)
  have hdir : ∀ v : FVar D W.rank V.rank,
      zOf θ V W hr X idx x (lineAt θ v.1 (unitMap 1 (BW v.1) v.2.1 v.2.2) 1) = u v := by
    intro v
    obtain ⟨l, rfl⟩ := vr.surjective v
    rw [zOf_unitMap hθ idx hx0 hd hB hv l]
    simp only [u, Equiv.symm_apply_apply]
  let lam : FVar D W.rank V.rank → (Fin V.rank → Fin g → ℂ) → ℂ := fun v z =>
    -(Real.pi * ∑ k, hx X bas idx x (u v k) (z k))
  let Dl : FVar D W.rank V.rank → ((Fin V.rank → Fin g → ℂ) → ℂ) → (Fin V.rank → Fin g → ℂ) → ℂ :=
    fun l Φ z => lam l z * Φ z + (1 / 2 : ℂ) * (fderiv ℝ Φ z (u l) - I * fderiv ℝ Φ z (I • u l))
  have hlam : ∀ l, (∀ a b, lam l (a + b) = lam l a + lam l b) ∧
      ∀ (t : ℂ) a, lam l (t • a) = conj t * lam l a := by
    intro l
    refine ⟨fun a b => ?_, fun t a => ?_⟩
    · simp only [lam, GlobalTheory.Dict.hx, Pi.add_apply, mulVec_add, star_add, dotProduct_add,
        Finset.sum_add_distrib]
      ring
    · simp only [lam, GlobalTheory.Dict.hx, Pi.smul_apply, mulVec_smul, star_smul, dotProduct_smul,
        smul_eq_mul, ← Finset.mul_sum, RCLike.star_def]
      ring
  have hops := GlobalTheory.Ker.CreOp.foldr_creation_zero _ _ u lam Θ hlam hΘ Dl (fun _ _ _ => rfl)
  let A := aPlusAll (heisO ψ V W) θ (fun τ => cplxO 1 (s τ)) (fun _ => 1) BW
  have key : ∀ L : List (FVar D W.rank V.rank), ∀ w : WO V W, w.map (finPart D) = 0 →
      L.foldr (fun i g => A i g) G w = gaussR X bas idx x (zOf θ V W hr X idx x w) *
        ((L.map c).prod * L.foldr Dl Θ (zOf θ V W hr X idx x w)) := by
    intro L
    induction L with
    | nil =>
      intro w hw
      rw [List.foldr_nil, hR.2 w hw, gaussR, neg_mul]
      simp [hΘ0]
    | cons a L ih =>
      intro w hw
      have hdf : Differentiable ℝ (L.foldr Dl Θ) := (hops L).1.differentiable (by simp)
      have h := crea_eq hψ hθ hV hn hM hS hx0 hd hs _ (fun z => (L.map c).prod * L.foldr Dl Θ z)
        (hdf.const_mul _) ih a.1 (unitMap 1 (BW a.1) a.2.1 a.2.2) (u a) (hdir a) w hw
      rw [List.foldr_cons]
      change ((fockScale D a.1 : ℂ)⁻¹) * crea (heisO ψ V W) θ a.1 (cplxO 1 (s a.1))
        (unitMap 1 (BW a.1) a.2.1 a.2.2) (L.foldr (fun i g => A i g) G) w = _
      have hf : (fockScale D a.1 : ℂ)⁻¹ = c₀ / 2 := by
        rw [fockScale, norm_embedding_hostFormConstant_eq, hc₀, Complex.ofReal_mul, _root_.mul_inv_rev]
        norm_num [div_eq_mul_inv]
      rw [h, fderiv_const_mul (hdf _), hf]
      simp only [List.foldr_cons, List.map_cons, List.prod_cons, _root_.smul_apply, smul_eq_mul]
      simp only [Dl, lam, c]
      ring
  have h0 : zOf θ V W hr X idx x 0 = 0 := by
    have := (GlobalTheory.AdTh.RealCoord.zOf_coordinates D ψ θ V W r g hr X bas idx hψ hθ hV hn hM hS x).2.1 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have hr0 : (0 : WO V W).map (finPart D) = 0 := by
    ext i j
    simp
  have hg0 : gaussR X bas idx x (0 : Fin V.rank → Fin g → ℂ) = 1 := by
    simp [gaussR, GlobalTheory.Dict.hx]
  have hsm := I2.contDiff_of_diff hΘ
  have main : ∀ Q : MvPolynomial (FVar D W.rank V.rank) ℂ,
      pureTensorO ψ θ V W (fun _ => 1) s (fun _ => 1) BW G Q 0 =
        polyDeriv (MvPolynomial.aeval (fun v => MvPolynomial.C (c v) * MvPolynomial.X (vr.symm v)) Q)
          (letterDir X hq idx) Θ 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on' with
    | add P P' hP hP' =>
      rw [map_add, map_add, I2.polyDeriv_add, ← hP, ← hP']
      rfl
    | monomial m a =>
      have e : MvPolynomial.monomial m a = a • MvPolynomial.monomial m (1 : ℂ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul, I2.polyDeriv_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      have h2 : pureTensorO ψ θ V W (fun _ => 1) s (fun _ => 1) BW G
          (MvPolynomial.monomial m (1 : ℂ)) = opPow A m G := by
        have := (MvPolynomial.basisMonomials (FVar D W.rank V.rank) ℂ).constr_basis ℂ
          (fun k => opPow A k G) m
        rwa [MvPolynomial.coe_basisMonomials] at this
      rw [h2, opPow, key _ 0 hr0, h0, hg0, one_mul, (hops _).2]
      refine Eq.trans ?_ (GlobalTheory.Ker.FockOrigin.polyDeriv_aeval_monomial c vr.symm _ hsm m 0).symm
      congr 1
      rw [I2.ct_iter_eq_itD_ofFn]
      congr 1
      exact List.ofFn_getElem_eq_map _ u
  rw [main, MvPolynomial.aeval_rename]
  have e : ((fun v => MvPolynomial.C (c v) * MvPolynomial.X (vr.symm v)) ∘ vr :
      _ → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin V.rank)) = fun l => MvPolynomial.C c₀ * MvPolynomial.X l := by
    funext l
    simp only [Function.comp_apply, c, Equiv.symm_apply_apply]
  rw [e, aeval_scale c₀ hP, I2.polyDeriv_smul]
  rfl
