-- Prove2me | solution 1 for GlobalTheory.T.real_stable_of_characters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:24:35.520439+00:00
-- url     : https://prove2.me/submissions/efba3c9e-d0c9-4472-9f66-39066b77672f

import Mathlib
import Definitions.hex_a8.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharacters
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_52.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealStableOfCharactersStatement
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec
import Theorems.hex_da.hex_16.Thm_GlobalTheory_AdelicU_exists_archEquiv_eq
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_e3.hex_4a.Thm_GlobalTheory_AdelicU_isEmbedding_matHom
import Theorems.hex_c3.hex_06.Thm_GlobalTheory_DefiniteQuotient_cmExt
import Theorems.hex_f1.hex_85.Thm_GlobalTheory_DefiniteQuotient_gram_hermND
import Theorems.hex_f9.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_cxRoots_spec
import Theorems.hex_bb.hex_b8.Thm_GlobalTheory_Orb_HasOrbInt_orbInt_eq
import Theorems.hex_5e.hex_be.Thm_GlobalTheory_Orb_archMat_apply
import Theorems.hex_50.hex_ba.Thm_GlobalTheory_RealPlaceCentraliser_borel
import Theorems.hex_8e.hex_e3.Thm_GlobalTheory_RealPlaceCentraliser_measFacts
import Theorems.hex_2c.hex_95.Thm_GlobalTheory_RealPlaceCentraliser_plusUnits_of_isIsom
import Theorems.hex_91.hex_01.Thm_GlobalTheory_RealPlaceCentraliser_topGrp
import Theorems.hex_91.hex_f8.Thm_GlobalTheory_RealPlaceCentraliser_torComm
import Theorems.hex_13.hex_4e.Thm_GlobalTheory_RealSigns_mem_weylSub
import Theorems.hex_af.hex_34.Thm_GlobalTheory_T_completionTensorAllRootsMap_bijective_cm
import Theorems.hex_00.hex_66.Thm_GlobalTheory_T_finsum_discreteSeriesCharacter_eq_weylCharacter
import Theorems.hex_99.hex_bc.Thm_GlobalTheory_T_isRegularSemisimple_torusEllipticElement_realPlace
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_T_pseudo_coefficient_regular_character
import Theorems.hex_8e.hex_75.Thm_GlobalTheory_TorCentTop_continuous_back
import Theorems.hex_e0.hex_a2.Thm_GlobalTheory_TorCentTop_continuous_torEmb
import Theorems.hex_3a.hex_e7.Thm_GlobalTheory_TorCentTop_torUnit_eq
import Theorems.hex_c5.hex_75.Thm_GlobalTheory_TorCentTop_torUnit_val
import Theorems.hex_8f.hex_a4.Thm_GlobalTheory_TrEll_GamAlg_charpoly_lmul
import Theorems.hex_33.hex_7a.Thm_GlobalTheory_TrEll_GamAlg_charpoly_mulMat
import Theorems.hex_f1.hex_64.Thm_GlobalTheory_TrEll_GamAlg_commute_mulMat
import Theorems.hex_38.hex_3a.Thm_GlobalTheory_TrEll_GamAlg_eq_zero_of_trBase
import Theorems.hex_de.hex_9f.Thm_GlobalTheory_TrEll_GamAlg_gam_mat
import Theorems.hex_4f.hex_03.Thm_GlobalTheory_TrEll_GamAlg_torUnit_injective
import Theorems.hex_fc.hex_60.Thm_GlobalTheory_TrEll_GamAlg_tor_comm
import Theorems.hex_76.hex_86.Thm_GlobalTheory_TrEll_RealClasses_conjTranspose_permM_mul
import Theorems.hex_8c.hex_80.Thm_GlobalTheory_TrEll_RealClasses_exists_reps
import Theorems.hex_4a.hex_99.Thm_GlobalTheory_TrEll_RealClasses_form_diagonal
import Theorems.hex_8a.hex_b6.Thm_GlobalTheory_TrEll_RealClasses_infEmb_hform
import Theorems.hex_16.hex_3f.Thm_GlobalTheory_TrEll_RealClasses_infEmb_hx
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_TrEll_RealClasses_permM_gram
import Theorems.hex_73.hex_22.Thm_GlobalTheory_TrEll_RealClasses_permM_mul_diagonal
import Theorems.hex_f1.hex_ef.Thm_GlobalTheory_TrEll_RealClasses_plus_real
import Theorems.hex_63.hex_bb.Thm_GlobalTheory_TrEll_RealTorus_PsiAll_apply
import Theorems.hex_58.hex_2f.Thm_GlobalTheory_TrEll_RealTorus_Psi_tmul
import Theorems.hex_89.hex_ec.Thm_GlobalTheory_TrEll_RealTorus_cxRoots_injective
import Theorems.hex_e8.hex_49.Thm_GlobalTheory_TrEll_RealTorus_exists_conjInv_root
import Theorems.hex_ef.hex_6c.Thm_GlobalTheory_TrEll_RealTorus_ext_real
import Theorems.hex_54.hex_2c.Thm_GlobalTheory_TrEll_RealTorus_finrank_Fld
import Theorems.hex_e4.hex_66.Thm_GlobalTheory_TrEll_RealTorus_psiL_alpha
import Theorems.hex_02.hex_40.Thm_GlobalTheory_TrEll_RealTorus_psiL_star
import Theorems.hex_2c.hex_a2.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_PlusPolynomialRoots_star__algebraMap_672790dfa340
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
variable (k : Type) [CommRing k] [Algebra F k]
variable {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable {P k J}
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Main
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem eq_mulMat {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)} {G : Matrix (Fin n) (Fin n) (k ⊗[F] E)}
    (hG : Commute G (mulMat φ ((1 : k) ⊗ₜ[F] alpha P))) :
    G = mulMat φ (φ.symm (G *ᵥ φ 1)) := by
  have key : ∀ y, G *ᵥ φ y = φ (φ.symm (G *ᵥ φ 1) * y) := fun y => by
    have e1 : φ y = mulMat φ y *ᵥ φ 1 := by rw [mulMat_mulVec, mul_one]
    rw [e1, Matrix.mulVec_mulVec, (commute_mulMat hG y).eq, ← Matrix.mulVec_mulVec, ← φ.apply_symm_apply (G *ᵥ φ 1),
      mulMat_mulVec, LinearEquiv.symm_apply_apply, mul_comm]
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨y, rfl⟩ := φ.surjective v
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, key, mulMat_mulVec]
end Main
end GlobalTheory.TrEll.GamAlg
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Cent
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem cent_gam [NumberField E] (x : plusUnits P k) {φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)}
    (h : IsIsom P k J x.1.1 φ) : cent (gam h) = (torEmb h).range := by
  have hA : (gam h).1.1 = mulMat φ ((1 : k) ⊗ₜ[F] alpha P) := gam_mat P h
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, MonoidHom.mem_range]
  constructor
  · intro hg
    have hc : Commute g.1.1 (mulMat φ ((1 : k) ⊗ₜ[F] alpha P)) := by
      rw [← hA]
      first
        | exact (congrArg (fun u : HA k σ J => u.1.1) hg)
        | exact (congrArg (fun u : HA k σ J => u.1.1) hg).symm
    set c := φ.symm (g.1.1 *ᵥ φ 1) with hcdef
    have hG : g.1.1 = mulMat φ c := eq_mulMat hc
    have hu : Formalism.UG.cT (sigR k σ) g.1.1 * JR k J * g.1.1 = JR k J := g.2
    have hn : c * sigR k (star' P) c = 1 := by
      have hz : x.1.1 * (c * sigR k (star' P) c - 1) = 0 := by
        apply eq_zero_of_trBase P k
        intro y
        have e := Formalism.UG.P.hform_mulVec (sigR k σ) (JR k J) g.1.1 (φ 1) (φ y)
        rw [hu] at e
        rw [hG, mulMat_mulVec, mulMat_mulVec] at e
        change Formalism.UG.hform (sigR k σ) (JR k J) (φ (c * 1)) (φ (c * y)) =
          Formalism.UG.hform (sigR k σ) (JR k J) (φ 1) (φ y) at e
        rw [h, h, hx, hx] at e
        rw [show x.1.1 * (c * sigR k (star' P) c - 1) * y =
            x.1.1 * (c * y) * sigR k (star' P) (c * 1) - x.1.1 * y * sigR k (star' P) 1 by
              rw [mul_one, map_one]; ring, map_sub, e, sub_self]
      exact sub_eq_zero.1 ((x.1.isUnit.mul_right_eq_zero).1 hz)
    let u : (k ⊗[F] Fld P)ˣ := ⟨c, sigR k (star' P) c, hn, by rw [mul_comm]; exact hn⟩
    refine ⟨⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u, ?_⟩, ?_⟩
    · change Formalism.UG.cT _ _ * _ * _ = _
      ext i j
      simp [Formalism.UG.cT, Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, JR, u, mul_comm, hn]
    · apply Subtype.ext
      apply Units.ext
      change mulMat φ (torUnit _).1 = g.1.1
      rw [hG]
      congr 1
      change (Matrix.GeneralLinearGroup.scalar (Fin 1) u).1.det = c
      rw [Matrix.det_fin_one]
      simp [u]
  · rintro ⟨t, rfl⟩
    change torEmb h t * torEmb h _ = torEmb h _ * torEmb h t
    rw [← map_mul, ← map_mul, tor_comm]
end Cent
end GlobalTheory.TrEll.GamAlg
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.GamAlg
section Main
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k] {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem mulMat_injective (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) : Function.Injective (mulMat φ) :=
  fun z z' e => by
    have h1 := mulMat_mulVec φ z 1
    have h2 := mulMat_mulVec φ z' 1
    rw [e, h2, mul_one, mul_one] at h1
    exact φ.injective h1.symm
end Main
end GlobalTheory.TrEll.GamAlg
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll
open GamAlg
theorem gam_charpoly_regular_cent : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
    ∀ (k : Type) [CommRing k] [Algebra F k], ∀ (x : plusUnits P k)
      (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ),
      (GlobalTheory.AdelicU.matHom k σ J (gam h)).1.charpoly = P.1.map (inclR k) ∧
      IsRegSS (GlobalTheory.AdelicU.matHom k σ J (gam h)).1 ∧ Function.Injective (torEmb h) ∧
      cent (gam h) = (torEmb h).range := by
  intro F E _ _ _ _ _ σ _ r n P J _ k _ _ x φ h
  have hcp : (GlobalTheory.AdelicU.matHom k σ J (gam h)).1.charpoly = P.1.map (inclR k) := by
    rw [gam_mat P h, charpoly_mulMat, charpoly_lmul]
  refine ⟨hcp, ?_, ?_, cent_gam x h⟩
  · change Polynomial.Separable _
    rw [hcp]
    exact (Irreducible.separable P.2.2.1).map
  · intro t s e
    apply torUnit_injective
    apply Units.ext
    apply mulMat_injective φ
    exact congrArg (fun u : HA k σ J => u.1.1) e
end GlobalTheory.TrEll
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torusElement_charpoly_regular_centralizer : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k : Type) [CommRing k] [Algebra F k], ∀ (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ), (GlobalTheory.AdelicU.matHom k σ J (gam h)).1.charpoly = P.1.map (inclR k) ∧ IsRegSS (GlobalTheory.AdelicU.matHom k σ J (gam h)).1 ∧ Function.Injective (torEmb h) ∧ cent (gam h) = (torEmb h).range := by
  first | exact @GlobalTheory.TrEll.gam_charpoly_regular_cent | exact GlobalTheory.TrEll.gam_charpoly_regular_cent | (intros; apply GlobalTheory.TrEll.gam_charpoly_regular_cent <;> assumption)
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TorCentTop
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] {σ : E →ₐ[F] E} {r n : ℕ}
  {P : PPol σ r} {J : Matrix (Fin n) (Fin n) E}
  {k : Type} [CommRing k] [Algebra F k] [TopologicalSpace k] [IsTopologicalRing k]
theorem torEquiv_cent : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k : Type) [CommRing k] [Algebra F k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ), ∃ e : Tor P k ≃ₜ* cent (gam h), (∀ t, (e t).1 = torEmb h t) ∧ ∀ dt : Measure (Tor P k), centMeas h dt = dt.map e := by
  intro F E _ _ _ _ _ σ hCM r n P J hJ k _ _ _ _ _ x φ h
  haveI : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hCM.2.2.1
  haveI : FiniteDimensional F (Fld P) := Module.Finite.trans E _
  obtain ⟨-, -, hinj, hrange⟩ := GlobalTheory.T.torusElement_charpoly_regular_centralizer F E σ hCM r n P J hJ k x φ h
  let e0 : Tor P k ≃* cent (gam h) := (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange.symm)
  have he : ∀ t, (e0 t).1 = torEmb h t := fun t => rfl
  have hs : ∀ s, torEmb h (e0.symm s) = s.1 := fun s => by rw [← he, e0.apply_symm_apply]
  have hback : ∀ s, (matHom k (star' P) (one₁ P) (e0.symm s)).1 0 0 = φ.symm ((matHom k σ J s.1).1 *ᵥ φ 1) :=
    fun s => by rw [← torUnit_val, GlobalTheory.TorCentTop.torUnit_eq h, hs]
  let e : Tor P k ≃ₜ* cent (gam h) :=
    { e0 with
      continuous_toFun := continuous_induced_rng.2 (GlobalTheory.TorCentTop.continuous_torEmb h)
      continuous_invFun := by
        refine (isEmbedding_matHom k (star' P) (one₁ P)).continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
        · refine continuous_matrix fun i j => ?_
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          change Continuous fun s => (matHom k (star' P) (one₁ P) (e0.symm s)).1 0 0
          simp only [hback]
          exact (GlobalTheory.TorCentTop.continuous_back φ).comp continuous_subtype_val
        · refine continuous_matrix fun i j => ?_
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          change Continuous fun s => (matHom k (star' P) (one₁ P) (e0.symm s))⁻¹.1 0 0
          simp only [← map_inv, hback]
          exact (GlobalTheory.TorCentTop.continuous_back φ).comp (continuous_subtype_val.comp continuous_inv) }
  refine ⟨e, fun t => rfl, fun dt => ?_⟩
  haveI : IsModuleTopology k (k ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (k ⊗[F] E) := IsModuleTopology.isTopologicalRing k _
  have eh : (k ⊗[F] E) ≃ₜ (Fin (Module.finrank F E) → k) :=
    let b := (Algebra.TensorProduct.basis k (Module.finBasis F E)).equivFun
    { b.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap }
  haveI : T2Space (k ⊗[F] E) := eh.isEmbedding.t2Space
  haveI : T2Space (GL (Fin n) (k ⊗[F] E)) := Units.isEmbedding_embedProduct.t2Space
  haveI : T2Space (HA k σ J) := (isEmbedding_matHom k σ J).t2Space
  have hset : (cent (gam h) : Set (HA k σ J)) = {g | gam h * g = g * gam h} := by
    ext g; simp [cent, Subgroup.mem_centralizer_iff]
  have hclosed : IsClosed (cent (gam h) : Set (HA k σ J)) := by
    rw [hset]; exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hf : (torEmb h : Tor P k → HA k σ J) = Subtype.val ∘ e := funext fun t => rfl
  unfold centMeas
  rw [hf, ← Measure.map_map measurable_subtype_coe (map_continuous e).measurable]
  exact (MeasurableEmbedding.subtype_coe hclosed.measurableSet).comap_map _
end GlobalTheory.TorCentTop
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.unitaryTorus_equiv_centralizer_with_measure : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r n : ℕ) (P : PPol σ r) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (k : Type) [CommRing k] [Algebra F k] [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] (x : plusUnits P k) (φ : (k ⊗[F] Fld P) ≃ₗ[k ⊗[F] E] (Fin n → k ⊗[F] E)) (h : IsIsom P k J x.1.1 φ), ∃ e : Tor P k ≃ₜ* cent (gam h), (∀ t, (e t).1 = torEmb h t) ∧ ∀ dt : Measure (Tor P k), centMeas h dt = dt.map e := by
  first | exact @GlobalTheory.TorCentTop.torEquiv_cent | exact GlobalTheory.TorCentTop.torEquiv_cent | (intros; apply GlobalTheory.TorCentTop.torEquiv_cent <;> assumption)
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
namespace GlobalTheory.RealPlaceCentraliser
theorem centMeas_real_place : ∀ {D : D7} (V : HSp D) (P : PPol D.sp.cm.sig V.rank) (ρ : D.what₂.Tau)
    (dt : Measure (Tor P (placeOf D ρ).Completion)) [dt.IsHaarMeasure] {x φ}
    (h : IsIsom P (placeOf D ρ).Completion V.gram x φ),
    (centMeas h dt).IsHaarMeasure ∧ (centMeas h dt).IsMulRightInvariant ∧
      (centMeas h dt).real univ = dt.real univ ∧
      (IsCompact (cent (gam h) : Set (GArch D.sp.cm.sig V.gram (placeOf D ρ))) ↔
        CompactSpace (Tor P (placeOf D ρ).Completion)) := by
  intro D V P ρ dt _ x φ h
  obtain ⟨u, rfl⟩ := plusUnits_of_isIsom V P ρ h
  have H := GlobalTheory.T.unitaryTorus_equiv_centralizer_with_measure D.host.F D.host.E D.sp.cm.sig (GlobalTheory.DefiniteQuotient.cmExt D) V.rank V.rank P V.gram
    (GlobalTheory.DefiniteQuotient.gram_hermND V) (placeOf D ρ).Completion u φ h
  obtain ⟨e, H2⟩ := H
  have hm := H2.2
  haveI : Module.Finite D.host.F D.host.E := inferInstance
  haveI : Module.Finite D.host.F (Fld P) := Module.Finite.trans D.host.E (Fld P)
  haveI := topGrp (placeOf D ρ).Completion D.sp.cm.sig V.gram
  haveI := topGrp (placeOf D ρ).Completion (star' P) (one₁ P)
  haveI := borel (placeOf D ρ).Completion D.sp.cm.sig V.gram
  haveI := borel (placeOf D ρ).Completion (star' P) (one₁ P)

  simp only [hm dt]
  have hc := torComm (placeOf D ρ).Completion (star' P) (one₁ P)
  have hf := measFacts (G := Tor P (placeOf D ρ).Completion) (H := cent (gam h)) hc e dt
  refine ⟨hf.1, hf.2.1, hf.2.2.1, ?_⟩
  rw [isCompact_iff_compactSpace]
  exact hf.2.2.2
end GlobalTheory.RealPlaceCentraliser
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.centralizer_torusEllipticElement_realPlace : ∀ {D : D7} (V : HSp D) (P : PPol D.sp.cm.sig V.rank) (ρ : D.what₂.Tau)
    (dt : Measure (Tor P (placeOf D ρ).Completion)) [dt.IsHaarMeasure] {x φ}
    (h : IsIsom P (placeOf D ρ).Completion V.gram x φ),
    (centMeas h dt).IsHaarMeasure ∧ (centMeas h dt).IsMulRightInvariant ∧
      (centMeas h dt).real univ = dt.real univ ∧
      (IsCompact (cent (gam h) : Set (GArch D.sp.cm.sig V.gram (placeOf D ρ))) ↔
        CompactSpace (Tor P (placeOf D ρ).Completion)) := by
  first | exact @GlobalTheory.RealPlaceCentraliser.centMeas_real_place | exact GlobalTheory.RealPlaceCentraliser.centMeas_real_place | (intros; apply GlobalTheory.RealPlaceCentraliser.centMeas_real_place <;> assumption)
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
section Poly
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) (r : ℕ)
variable {σ r} (P : PPol σ r)
end Poly
end GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.RealTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  (P : PPol σ r) {w : InfinitePlace F} (τ : EmbOver E w)
end GlobalTheory.TrEll.RealTorus
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory.TrEll.RealTorus
theorem GlobalTheory.TrEll.realTorus_norm_cxRoots : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (w : InfinitePlace F) (τ : EmbOver E w), Function.Bijective (PsiAll P τ) → CompactSpace (Tor P w.Completion) → ∀ i, ‖cxRoots τ.1 P i‖ = 1 := by
  intro F E _ _ _ _ _ σ hCM r P w τ hB hK i
  have hw : w.IsReal := by haveI := hCM.1; exact IsTotallyReal.isReal w
  obtain ⟨π, hπ⟩ : ∃ π : Fin r → Fin r, ∀ m, cxRoots τ.1 P (π m) = (conj (cxRoots τ.1 P m))⁻¹ :=
    ⟨fun m => (exists_conjInv_root P τ hCM m).choose, fun m => (exists_conjInv_root P τ hCM m).choose_spec⟩
  have hinv : ∀ m, π (π m) = m := fun m =>
    cxRoots_injective P τ (by rw [hπ, hπ, map_inv₀, Complex.conj_conj, inv_inv])
  have hpsi : ∀ m, (psiL P τ m).comp (star' P : Fld P →+* Fld P) = (starRingEnd ℂ).comp (psiL P τ (π m)) := by
    intro m
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun e => ?_) ?_
    · change psiL P τ m (star' P (algebraMap E (Fld P) e)) = conj (psiL P τ (π m) (algebraMap E (Fld P) e))
      rw [star'_algebraMap, psiL_algebraMap, psiL_algebraMap]
      exact hCM.2.2.2 τ.1 e
    · change psiL P τ m (star' P (alpha P)) = conj (psiL P τ (π m) (alpha P))
      rw [star'_alpha, map_inv₀, psiL_alpha, psiL_alpha, hπ, map_inv₀, Complex.conj_conj]
  have hsig : ∀ m y, Psi P τ m (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR w.Completion (star' P) y) = conj (Psi P τ (π m) y) := by
    intro m y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a l =>
      change Psi P τ m (a ⊗ₜ[F] star' P l) = _
      rw [Psi_tmul, Psi_tmul, map_mul, ← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply hw a,
        Complex.conj_ofReal]
      exact congrArg _ (RingHom.congr_fun (hpsi m) l)
  have h0 : cxRoots τ.1 P i ≠ 0 := by
    rw [← psiL_alpha P τ i]; exact (_root_.map_ne_zero _).2 (alpha_ne_zero P)
  suffices hfix : π i = i by
    have e := hπ i
    rw [hfix] at e
    have h1 : cxRoots τ.1 P i * conj (cxRoots τ.1 P i) = 1 := by
      nth_rw 1 [e]
      exact inv_mul_cancel₀ ((_root_.map_ne_zero _).2 h0)
    rw [Complex.mul_conj, ← Complex.sq_norm] at h1
    have h2 : ‖cxRoots τ.1 P i‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg (cxRoots τ.1 P i)]

  by_contra hji

  have hcont : Continuous (fun g : Tor P w.Completion => ‖Psi P τ i (g.1.1 0 0)‖) := by
    letI : Algebra w.Completion ℂ := (InfinitePlace.Completion.extensionEmbedding w).toAlgebra
    haveI : ContinuousSMul w.Completion ℂ :=
      continuousSMul_of_algebraMap _ _ (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous
    haveI : IsModuleTopology w.Completion (w.Completion ⊗[F] Fld P) := ⟨rfl⟩
    let L : w.Completion ⊗[F] Fld P →ₗ[w.Completion] ℂ :=
      { toFun := Psi P τ i
        map_add' := map_add _
        map_smul' := by
          intro c y
          have : c • y = (c ⊗ₜ[F] (1 : Fld P)) * y := by
            rw [Algebra.smul_def]; rfl
          rw [this, map_mul, Psi_tmul, map_one, mul_one]; rfl }
    have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
    have hv : Continuous (fun g : Tor P w.Completion => (g.1.1 : Matrix (Fin 1) (Fin 1) (w.Completion ⊗[F] Fld P))) :=
      Units.continuous_val.comp continuous_subtype_val
    exact continuous_norm.comp (hL.comp (hv.matrix_elem 0 0))
  obtain ⟨M, hM⟩ := (isCompact_range hcont).bddAbove
  obtain ⟨j, hj⟩ : ∃ j, π i = j := ⟨_, rfl⟩
  have hji' : j ≠ i := by rw [← hj]; exact hji
  have hπj : π j = i := by rw [← hj]; exact hinv i
  have hne : ∀ m, m ≠ j → π m ≠ i := fun m hm h => hm (by have := hinv m; rw [h, hj] at this; exact this.symm)
  have hne' : ∀ m, m ≠ i → π m ≠ j := fun m hm h => hm (by have := hinv m; rw [h, hπj] at this; exact this.symm)
  set t : ℝ := max M 0 + 1 with ht
  have ht0 : 0 < t := by positivity
  let v : Fin r → ℂ := fun m => if m = i then (t : ℂ) else if m = j then (t : ℂ)⁻¹ else 1
  obtain ⟨y, hy⟩ := hB.2 v
  have hyv : ∀ m, Psi P τ m y = v m := fun m => congrFun hy m
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hyy : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR w.Completion (star' P) y * y = 1 := by
    apply hB.1
    funext m
    rw [map_mul, map_one, Pi.mul_apply, PsiAll_apply, PsiAll_apply, hsig, hyv, hyv, Pi.one_apply]
    by_cases hmi : m = i
    · rw [hmi, hj]
      simp [v, hji', htc]
    · by_cases hmj : m = j
      · rw [hmj, hπj]
        simp [v, hji', htc]
      · simp [v, hmi, hmj, hne m hmj, hne' m hmi]
  let u : (w.Completion ⊗[F] Fld P)ˣ := ⟨y, Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR w.Completion (star' P) y, by rw [mul_comm]; exact hyy, hyy⟩
  let g : Tor P w.Completion := ⟨Matrix.GeneralLinearGroup.scalar (Fin 1) u, by
    change Formalism.UG.cT _ _ * _ * _ = _
    ext a b
    simp [Formalism.UG.cT, Matrix.mul_apply, Subsingleton.elim a 0, Subsingleton.elim b 0, JR, inclR, u, ← Algebra.TensorProduct.one_def, hyy]⟩
  have hg : ‖Psi P τ i (g.1.1 0 0)‖ = t := by
    have : g.1.1 0 0 = y := by simp [g, u]
    rw [this, hyv]
    simp [v, abs_of_pos ht0]
  have hle : ‖Psi P τ i (g.1.1 0 0)‖ ≤ M := hM ⟨g, rfl⟩
  rw [hg] at hle
  have : M < t := by rw [ht]; linarith [le_max_left M 0]
  linarith
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll GlobalTheory.TrEll.RealTorus
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.torusFieldComplexRoots_norm_eq_one_compact : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (w : InfinitePlace F) (τ : EmbOver E w), Function.Bijective (PsiAll P τ) → CompactSpace (Tor P w.Completion) → ∀ i, ‖cxRoots τ.1 P i‖ = 1 := by
  first | exact @GlobalTheory.TrEll.realTorus_norm_cxRoots | exact GlobalTheory.TrEll.realTorus_norm_cxRoots | (intros; apply GlobalTheory.TrEll.realTorus_norm_cxRoots <;> assumption)
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
namespace GlobalTheory.TrEll.RealTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  (P : PPol σ r) {w : InfinitePlace F} (τ : EmbOver E w)
theorem trace_eq_sum (y : Fld P) : τ.1 (Algebra.trace E (Fld P) y) = ∑ i, psiL P τ i y := by
  letI : Algebra E ℂ := τ.1.toAlgebra
  haveI : Algebra.IsSeparable E (Fld P) := Algebra.IsAlgebraic.isSeparable_of_perfectField

  let emb : Fin r → (Fld P →ₐ[E] ℂ) := fun i =>
    { psiL P τ i with commutes' := fun e => psiL_algebraMap P τ i e }
  have hinj : Function.Injective emb := by
    intro i j h
    apply cxRoots_injective P τ
    have h' := congrArg (fun f : Fld P →ₐ[E] ℂ => f (alpha P)) h
    have halpha (s : Fin r) : psiL P τ s (alpha P) = cxRoots τ.1 P s := AdjoinRoot.lift_root _
    simpa [emb,halpha] using h'
  have hcard : Fintype.card (Fin r) = Fintype.card (Fld P →ₐ[E] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, finrank_Fld]
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).2 ⟨hinj, hcard⟩
  have htr := trace_eq_sum_embeddings (K := E) (L := Fld P) (E := ℂ) (x := y)
  rw [show τ.1 (Algebra.trace E (Fld P) y) = algebraMap E ℂ (Algebra.trace E (Fld P) y) from rfl, htr]
  exact (Fintype.sum_bijective emb hbij (fun i => psiL P τ i y) (fun g => g y) (fun i => rfl)).symm
end GlobalTheory.TrEll.RealTorus
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory.TrEll.RealTorus
theorem GlobalTheory.TrEll.realTorus_split : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (w : InfinitePlace F) (τ : EmbOver E w), CompactSpace (Tor P w.Completion) → ∃ Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ), (∀ y i, Ψ (sigR w.Completion (star' P) y) i = conj (Ψ y i)) ∧ (∀ e i, Ψ (algebraMap (w.Completion ⊗[F] E) _ e) i = infEmb τ e) ∧ Ψ (1 ⊗ₜ[F] alpha P) = cxRoots τ.1 P ∧ (∀ y, infEmb τ (trBase P w.Completion y) = ∑ i, Ψ y i) ∧ Function.Injective (cxRoots τ.1 P) ∧ ∀ i, ‖cxRoots τ.1 P i‖ = 1 := by
  intro F E _ _ _ _ _ σ hCM r P w τ hc
  have hbij := GlobalTheory.T.completionTensorAllRootsMap_bijective_cm F E σ hCM r P w τ
  have hnorm := GlobalTheory.T.torusFieldComplexRoots_norm_eq_one_compact F E σ hCM r P w τ hbij hc
  have hw : w.IsReal := hCM.1.isReal w
  refine ⟨RingEquiv.ofBijective (PsiAll P τ) hbij, ?_, ?_, ?_, ?_, cxRoots_injective P τ, hnorm⟩
  · intro y i
    simp only [RingEquiv.ofBijective_apply, PsiAll_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      rw [show sigR w.Completion (star' P) (a ⊗ₜ[F] y) = a ⊗ₜ[F] star' P y from rfl]
      rw [Psi_tmul, Psi_tmul, psiL_star P τ hCM i (hnorm i), map_mul, ext_real a hw]
    | add x y hx hy => simp only [map_add, hx, hy]
  · intro e i
    simp only [RingEquiv.ofBijective_apply, PsiAll_apply]
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul a e =>
      rw [show algebraMap (w.Completion ⊗[F] E) (w.Completion ⊗[F] Fld P) (a ⊗ₜ[F] e) =
        a ⊗ₜ[F] algebraMap E (Fld P) e from rfl]
      rw [Psi_tmul, infEmb_tmul, psiL_algebraMap]
    | add x y hx hy => simp only [map_add, hx, hy]
  · funext i
    simp only [RingEquiv.ofBijective_apply, PsiAll_apply, Psi_tmul, map_one, psiL_alpha, one_mul]
  · intro y
    simp only [RingEquiv.ofBijective_apply, PsiAll_apply]
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a y =>
      rw [show trBase P w.Completion (a ⊗ₜ[F] y) = a ⊗ₜ[F] Algebra.trace E (Fld P) y from rfl]
      rw [infEmb_tmul, trace_eq_sum P τ y, Finset.mul_sum]
      simp only [Psi_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.compact_unitaryTorus_real_place_tensor_eq_complex_pow : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (r : ℕ) (P : PPol σ r) (w : InfinitePlace F) (τ : EmbOver E w), CompactSpace (Tor P w.Completion) → ∃ Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ), (∀ y i, Ψ (sigR w.Completion (star' P) y) i = conj (Ψ y i)) ∧ (∀ e i, Ψ (algebraMap (w.Completion ⊗[F] E) _ e) i = infEmb τ e) ∧ Ψ (1 ⊗ₜ[F] alpha P) = cxRoots τ.1 P ∧ (∀ y, infEmb τ (trBase P w.Completion y) = ∑ i, Ψ y i) ∧ Function.Injective (cxRoots τ.1 P) ∧ ∀ i, ‖cxRoots τ.1 P i‖ = 1 := by
  first | exact @GlobalTheory.TrEll.realTorus_split | exact GlobalTheory.TrEll.realTorus_split | (intros; apply GlobalTheory.TrEll.realTorus_split <;> assumption)
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
open GlobalTheory.TrEll
noncomputable section
namespace GlobalTheory.RealSigns
theorem of_cosets (hR : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (P : PPol D.sp.cm.sig V.rank) (ρ : D.what₂.Tau), CompactSpace (Tor P (placeOf D ρ).Completion) → ∀ WK : Subgroup (Equiv.Perm (Fin V.rank)), (∀ w, w ∈ WK ↔ w ∈ GlobalTheory.HCChar.compactWeyl (M.ε ρ)) → ∃ (T : Finset (Equiv.Perm (Fin V.rank))) (b : XSet P (placeOf D ρ).Completion V.gram ≃ T), Function.Bijective (fun p : WK × T => ((p.2 : Equiv.Perm (Fin V.rank)))⁻¹ * (p.1 : Equiv.Perm (Fin V.rank))) ∧ ∀ (q : XSet P (placeOf D ρ).Completion V.gram) (γ : GArch D.sp.cm.sig V.gram (placeOf D ρ)), HasCls P (placeOf D ρ).Completion V.gram γ q.1 → ∃ g, frameMat M ρ (g * γ * g⁻¹) = Matrix.diagonal fun i => cxRoots (embOverOf D ρ).1 P ((b q : Equiv.Perm (Fin V.rank))⁻¹ i)) : ∀ {D : D7} (V : HSp D) {S : D.what₂.Tau → SPar} (M : DSModel V S) (ρ : D.what₂.Tau)
    (P : PPol D.sp.cm.sig V.rank), CompactSpace (Tor P (placeOf D ρ).Completion) →
    (XSet P (placeOf D ρ).Completion V.gram).Finite ∧
      ∃ (y : XSet P (placeOf D ρ).Completion V.gram → Equiv.Perm (Fin V.rank))
        (θ : XSet P (placeOf D ρ).Completion V.gram → Fin V.rank → ℝ),
        Function.Bijective (fun p : compactWeyl (M.ε ρ) × XSet P (placeOf D ρ).Completion V.gram =>
          (y p.2)⁻¹ * p.1.1) ∧
        (∀ q a, Complex.exp (θ q a * Complex.I) = cxRoots (embOverOf D ρ).1 P ((y q)⁻¹ a)) ∧
        ∀ q, ∃ g : GArch D.sp.cm.sig V.gram (placeOf D ρ), frameMat M ρ (g⁻¹ * gam q.2.choose_spec.choose_spec.2 * g) =
          Matrix.diagonal fun a => Complex.exp (θ q a * Complex.I) := by
  intro D V S M ρ P hc
  have hR' := hR D V S M P ρ hc (weylSub (M.ε ρ)) (mem_weylSub (M.ε ρ))
  obtain ⟨T, b, hbij, hconj⟩ := hR'
  have hfin : (XSet P (placeOf D ρ).Completion V.gram).Finite :=
    Set.finite_coe_iff.1 (Finite.of_equiv _ b.symm)
  have h1 := @GlobalTheory.T.compact_unitaryTorus_real_place_tensor_eq_complex_pow D.host.F D.host.E _ _ _ _ _ D.sp.cm.sig (GlobalTheory.AdelicU.isCMExt_host D) V.rank P
    (placeOf D ρ) (embOverOf D ρ)
  have hnorm : ∀ i, ‖cxRoots (embOverOf D ρ).1 P i‖ = 1 := by
    obtain ⟨Ψ, h3⟩ := h1 (by convert hc using 0)
    exact h3.2.2.2.2.2
  have hexp : ∀ z : ℂ, ‖z‖ = 1 → Complex.exp (Complex.arg z * Complex.I) = z := fun z hz => by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at h
  refine ⟨hfin, fun q => (b q : Equiv.Perm (Fin V.rank)),
    fun q a => Complex.arg (cxRoots (embOverOf D ρ).1 P (((b q : Equiv.Perm (Fin V.rank)))⁻¹ a)), ?_,
    fun q a => hexp _ (hnorm _), ?_⟩
  · let e : GlobalTheory.HCChar.compactWeyl (M.ε ρ) ≃ weylSub (M.ε ρ) :=
      { toFun := fun w => ⟨w.1, (mem_weylSub _ _).2 w.2⟩, invFun := fun w => ⟨w.1, (mem_weylSub _ _).1 w.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact hbij.comp (Equiv.prodCongr e b).bijective
  · intro q
    have hq : HasCls P (placeOf D ρ).Completion V.gram (gam q.2.choose_spec.choose_spec.2) q.1 :=
      ⟨_, _, q.2.choose_spec.choose_spec.2, q.2.choose_spec.choose_spec.1, rfl⟩
    have hc2 := hconj q (gam q.2.choose_spec.choose_spec.2) hq
    obtain ⟨g, hg⟩ := hc2
    refine ⟨g⁻¹, (congrArg (fun h => frameMat M ρ (h * gam q.2.choose_spec.choose_spec.2 * g⁻¹)) (inv_inv g)).trans (hg.trans ?_)⟩
    exact congrArg Matrix.diagonal (funext fun a => (hexp _ (hnorm _)).symm)
end GlobalTheory.RealSigns
end
end
section
open MeasureTheory Set Filter GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.SplitWeil NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (conv starFn IsTopIrreducible)
open scoped TensorProduct Topology Pointwise ComplexConjugate ContDiff Matrix
noncomputable section
namespace GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable {σ J L} {fa : ∀ w, GArch σ J w → ℂ} {ff : ∀ v, GLoc σ J v → ℂ}
variable [Submodule.IsLattice E L]
attribute [local instance] TypeData.acg TypeData.mod TypeData.fd
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {S : D.what₂.Tau → SPar} (M : DSModel V S)
end Record
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
namespace GlobalTheory.Orb
section Record
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
end Record
end GlobalTheory.Orb
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
private lemma sign_lemma' (a : ℝ) (ha : a ≠ 0) :
    (Real.sqrt |a|)⁻¹ * a * (Real.sqrt |a|)⁻¹ = if 0 < a then 1 else -1 := by
  have hs : (Real.sqrt |a|)⁻¹ * (Real.sqrt |a|)⁻¹ = |a|⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (abs_nonneg a)]
  calc (Real.sqrt |a|)⁻¹ * a * (Real.sqrt |a|)⁻¹ = a * ((Real.sqrt |a|)⁻¹ * (Real.sqrt |a|)⁻¹) := by ring
    _ = a * |a|⁻¹ := by rw [hs]
    _ = _ := by
      split_ifs with h
      · rw [abs_of_pos h, mul_inv_cancel₀ ha]
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) ha), inv_neg, mul_neg, mul_inv_cancel₀ ha]
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
theorem exists_conj_diag (ε : Fin r → Bool) (x : Fin r → ℝ) (hx : ∀ i, x i ≠ 0) (N : Matrix (Fin r) (Fin r) ℂ)
    (h : Nᴴ * Formalism.REAL.Jm ε * N = Matrix.diagonal fun i => (x i : ℂ)) (y : Equiv.Perm (Fin r))
    (hy : ε ∘ y = fun i => decide (0 < x i)) (m : Matrix (Fin r) (Fin r) ℂ) (c : Fin r → ℂ)
    (hm : m * N = N * Matrix.diagonal c) :
    ∃ G ∈ Formalism.MainNotions.S.UJset ε, G * m = Matrix.diagonal (fun i => c (y⁻¹ i)) * G := by
  classical
  have hPP : (permM y)ᴴ * permM y = 1 := conjTranspose_permM_mul y
  have hPP' : permM y * (permM y)ᴴ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (y⁻¹ i)]
    · by_cases hij : i = j
      · subst hij
        simp [permM]
      · simp [permM, Matrix.one_apply, hij, Ne.symm hij]
    · intro k _ hk
      have hik : i ≠ y k := fun e => hk (by simp [e])
      simp [permM, hik]
    · simp
  let S : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i => (((Real.sqrt |x i|)⁻¹ : ℝ) : ℂ)
  have hS : Sᴴ = S := by simp [S, Matrix.diagonal_conjTranspose]
  have hSxS : S * Matrix.diagonal (fun i => (x i : ℂ)) * S = Formalism.REAL.Jm (ε ∘ y) := by
    rw [hy]
    simp only [S, Matrix.diagonal_mul_diagonal, Formalism.REAL.Jm]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, sign_lemma' (x i) (hx i)]
    by_cases h0 : 0 < x i <;> simp [h0]
  let Q : Matrix (Fin r) (Fin r) ℂ := N * S * (permM y)ᴴ
  have hQ : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε := by
    have e1 : Qᴴ * Formalism.REAL.Jm ε * Q = permM y * (S * (Nᴴ * Formalism.REAL.Jm ε * N) * S) * (permM y)ᴴ := by
      simp only [Q, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_assoc]
    rw [e1, h, hSxS, ← permM_gram]
    calc permM y * ((permM y)ᴴ * Formalism.REAL.Jm ε * permM y) * (permM y)ᴴ
        = (permM y * (permM y)ᴴ) * Formalism.REAL.Jm ε * (permM y * (permM y)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by rw [hPP', Matrix.one_mul, Matrix.mul_one]
  have hDc : Matrix.diagonal c * (permM y)ᴴ = (permM y)ᴴ * Matrix.diagonal (fun i => c (y⁻¹ i)) := by
    calc Matrix.diagonal c * (permM y)ᴴ = (permM y)ᴴ * (permM y * Matrix.diagonal c) * (permM y)ᴴ := by
          rw [← Matrix.mul_assoc, hPP, Matrix.one_mul]
      _ = (permM y)ᴴ * Matrix.diagonal (fun i => c (y⁻¹ i)) * (permM y * (permM y)ᴴ) := by
          rw [permM_mul_diagonal]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPP', Matrix.mul_one]
  have hcS : Matrix.diagonal c * S = S * Matrix.diagonal c := by
    simp only [S, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    ring
  have hmQ : m * Q = Q * Matrix.diagonal (fun i => c (y⁻¹ i)) := by
    calc m * Q = (m * N) * S * (permM y)ᴴ := by simp only [Q, Matrix.mul_assoc]
      _ = N * (Matrix.diagonal c * S) * (permM y)ᴴ := by rw [hm]; simp only [Matrix.mul_assoc]
      _ = N * S * (Matrix.diagonal c * (permM y)ᴴ) := by rw [hcS]; simp only [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal (fun i => c (y⁻¹ i)) := by rw [hDc]; simp only [Q, Matrix.mul_assoc]
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
    simp only [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num
  have hdet : IsUnit Q.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := Formalism.REAL.Jm ε * Qᴴ * Formalism.REAL.Jm ε)
    calc Formalism.REAL.Jm ε * Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε * (Qᴴ * Formalism.REAL.Jm ε * Q) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, hJJ]
  refine ⟨Q⁻¹, ?_, ?_⟩
  · show (Q⁻¹)ᴴ * Formalism.REAL.Jm ε * Q⁻¹ = Formalism.REAL.Jm ε
    calc (Q⁻¹)ᴴ * Formalism.REAL.Jm ε * Q⁻¹ = (Q⁻¹)ᴴ * (Qᴴ * Formalism.REAL.Jm ε * Q) * Q⁻¹ := by rw [hQ]
      _ = (Q * Q⁻¹)ᴴ * Formalism.REAL.Jm ε * (Q * Q⁻¹) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Formalism.REAL.Jm ε := by
          rw [Matrix.mul_nonsing_inv Q hdet, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · calc Q⁻¹ * m = Q⁻¹ * (m * Q) * Q⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv Q hdet, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => c (y⁻¹ i)) * Q⁻¹ := by
          rw [hmQ]
          simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
noncomputable section
namespace GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapU mapH extH diagH)
open GlobalTheory.AutFunCompare (HA_ext mapH_extH_self mapH_extH_zero continuous_mapH continuous_extH evW sgW sgW_mul)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
section Arch
variable {σ} {w : InfinitePlace F}
end Arch
end GlobalTheory.AdelicU
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
theorem exists_isIsom (hc : IsCMExt F E σ) (h1 : ∀ y i, Ψ (sigR w.Completion (star' P) y) i = conj (Ψ y i))
    (h2 : ∀ e i, Ψ (algebraMap (w.Completion ⊗[F] E) _ e) i = infEmb τ e)
    (h4 : ∀ y, infEmb τ (trBase P w.Completion y) = ∑ i, Ψ y i) (x : w.Completion ⊗[F] Fld P)
    (N : Matrix (Fin r) (Fin r) ℂ) (hN : IsUnit N.det) (h : Nᴴ * J.map τ.1 * N = Matrix.diagonal (Ψ x)) :
    ∃ φ, IsIsom P w.Completion J x φ := by
  classical
  have hbij := infEmb_bijective hc τ
  obtain ⟨ι, hι'⟩ : ∃ ι : w.Completion ⊗[F] E ≃+* ℂ, ∀ a, infEmb τ a = ι a :=
    ⟨RingEquiv.ofBijective (infEmb τ) hbij, fun _ => rfl⟩
  have hsm : ∀ (e : w.Completion ⊗[F] E) (y : w.Completion ⊗[F] Fld P), Ψ (e • y) = ι e • Ψ y := by
    intro e y
    rw [Algebra.smul_def, map_mul]
    funext i
    simp [h2, hι']
  obtain ⟨f, hf⟩ : ∃ f : (w.Completion ⊗[F] Fld P) →ₗ[w.Completion ⊗[F] E] (Fin r → w.Completion ⊗[F] E),
      ∀ y i, ι (f y i) = (N *ᵥ Ψ y) i := by
    refine ⟨{ toFun := fun y i => ι.symm ((N *ᵥ Ψ y) i)
              map_add' := fun y y' => ?_
              map_smul' := fun e y => ?_ }, fun y i => by simp⟩
    · funext i
      apply ι.injective
      simp [Matrix.mulVec_add]
    · funext i
      apply ι.injective
      simp [hsm, Matrix.mulVec_smul]
  have hinj : Function.Injective f := by
    intro y y' hyy
    have e1 : N *ᵥ Ψ y = N *ᵥ Ψ y' := funext fun i => by rw [← hf, ← hf, hyy]
    have e2 := congrArg (fun v => N⁻¹ *ᵥ v) e1
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec] at e2
    exact Ψ.injective e2
  have hsur : Function.Surjective f := by
    intro u
    refine ⟨Ψ.symm (N⁻¹ *ᵥ fun i => ι (u i)), ?_⟩
    funext i
    apply ι.injective
    rw [hf, RingEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec]
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsur⟩, ?_⟩
  intro y y'
  have hφ : ∀ z, infEmb τ ∘ (LinearEquiv.ofBijective f ⟨hinj, hsur⟩) z = N *ᵥ Ψ z := fun z => by
    funext i
    rw [Function.comp_apply, hι']
    exact hf z i
  apply ι.injective
  rw [← hι', ← hι', infEmb_hform (J := J) (τ := τ) hc, infEmb_hx h1 h4, hφ, hφ, ← h, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
private theorem torUnit_diagH_alphaRat_eq_one_tmul_alpha {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
    (P : PPol σ r) (k : Type) [CommRing k] [Algebra F k] :
    ((torUnit (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.diagH (star' P) (one₁ P) k (alphaRat P)) : (k ⊗[F] Fld P)ˣ) : k ⊗[F] Fld P) =
      1 ⊗ₜ[F] alpha P := by
  change Matrix.det ((HA.mat k (star' P) (one₁ P) (GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.diagH (star' P) (one₁ P) k (alphaRat P)) :
    GL (Fin 1) (k ⊗[F] Fld P)) : Matrix (Fin 1) (Fin 1) (k ⊗[F] Fld P)) = _
  rw [Matrix.det_unique]
  show ((Matrix.scalar (Fin 1) (alpha P)).map (fun a => (1 : k) ⊗ₜ[F] a)) 0 0 = 1 ⊗ₜ[F] alpha P
  simp
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
theorem exists_matrix (hc : IsCMExt F E σ) (h1 : ∀ y i, Ψ (sigR w.Completion (star' P) y) i = conj (Ψ y i))
    (h2 : ∀ e i, Ψ (algebraMap (w.Completion ⊗[F] E) _ e) i = infEmb τ e)
    (h4 : ∀ y, infEmb τ (trBase P w.Completion y) = ∑ i, Ψ y i) {x : w.Completion ⊗[F] Fld P}
    {φ : (w.Completion ⊗[F] Fld P) ≃ₗ[w.Completion ⊗[F] E] (Fin r → w.Completion ⊗[F] E)}
    (h : IsIsom P w.Completion J x φ) :
    ∃ N : Matrix (Fin r) (Fin r) ℂ, Nᴴ * J.map τ.1 * N = Matrix.diagonal (Ψ x) ∧
      archMat σ J τ (gam h) * N = N * Matrix.diagonal (Ψ (1 ⊗ₜ[F] alpha P)) := by
  classical
  have hsurj := (infEmb_bijective hc τ).2
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin r) (Fin r) ℂ, ∀ y, infEmb τ ∘ φ y = N *ᵥ Ψ y := by
    refine ⟨Matrix.of fun i j => infEmb τ (φ (Ψ.symm (Pi.single j 1)) i), fun y => ?_⟩
    choose e he using fun j => hsurj (Ψ y j)
    have hy : y = ∑ j, e j • Ψ.symm (Pi.single j 1) := by
      apply Ψ.injective
      funext i
      rw [map_sum, Finset.sum_apply]
      simp only [Algebra.smul_def, map_mul, Pi.mul_apply, h2, he, RingEquiv.apply_symm_apply, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    funext i
    conv_lhs => rw [hy]
    simp only [Function.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, he,
      Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨N, ?_, ?_⟩
  · have key : ∀ a b : Fin r → ℂ, a ⬝ᵥ ((Nᴴ * J.map τ.1 * N) *ᵥ b) = a ⬝ᵥ (Matrix.diagonal (Ψ x) *ᵥ b) := by
      intro a b
      have e1 := infEmb_hform (J := J) (τ := τ) hc (φ (Ψ.symm (star a))) (φ (Ψ.symm b))
      rw [h, infEmb_hx h1 h4, hN, hN, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, star_star,
        Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, star_star] at e1
      exact e1.symm
    ext i j
    have e2 : (Nᴴ * J.map τ.1 * N) i j = (Pi.single i (1 : ℂ) : Fin r → ℂ) j * Ψ x j := by simpa using key (Pi.single i 1) (Pi.single j 1)
    rw [e2, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Pi.single_apply, Ne.symm hij]
  · have ht := torUnit_diagH_alphaRat_eq_one_tmul_alpha P w.Completion
    have hg : ((matHom w.Completion σ J (gam h) : GL (Fin r) (w.Completion ⊗[F] E)) :
        Matrix (Fin r) (Fin r) (w.Completion ⊗[F] E)) = mulMat φ (1 ⊗ₜ[F] alpha P) := by
      rw [← ht]; rfl
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    obtain ⟨y, rfl⟩ := Ψ.surjective v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hN, archMat_apply]
    have hm : ((matHom w.Completion σ J (gam h)).1.map (infEmb τ)) *ᵥ (infEmb τ ∘ φ y) =
        infEmb τ ∘ (mulMat φ (1 ⊗ₜ[F] alpha P) *ᵥ φ y) := by
      rw [← hg]
      funext i
      simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    rw [hm, mulMat_mulVec, hN, map_mul]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
    rfl
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
private lemma eq_zero_of_mem_span_single_of_not {r : ℕ} (p : Fin r → Prop) (w : Fin r → ℂ)
    (hw : w ∈ Submodule.span ℂ (Set.range fun i : {i // p i} => (Pi.single i.1 1 : Fin r → ℂ))) :
    ∀ k, ¬ p k → w k = 0 := by
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro k hk
    have hne : k ≠ i.1 := fun h => hk (by rw [h]; exact i.2)
    simp [Pi.single_apply, hne]
  | zero => intro k _; rfl
  | add y z _ _ hy hz => intro k hk; simp [hy k hk, hz k hk]
  | smul a y _ hy => intro k hk; simp [hy k hk]
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
private lemma eq_zero_of_sum_weighted_normSq_nonpos {r : ℕ} (x : Fin r → ℝ) (w : Fin r → ℂ) (hw : ∀ k, ¬ 0 < x k → w k = 0)
    (hs : ∑ k, x k * Complex.normSq (w k) ≤ 0) : w = 0 := by
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ x k * Complex.normSq (w k) := by
    intro k _
    by_cases hk : 0 < x k
    · exact mul_nonneg hk.le (Complex.normSq_nonneg _)
    · rw [hw k hk, map_zero, mul_zero]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hs (Finset.sum_nonneg hnn))
  funext k
  by_cases hk : 0 < x k
  · rcases mul_eq_zero.1 (hz k (Finset.mem_univ k)) with h0 | h0
    · exact absurd h0 hk.ne'
    · exact Complex.normSq_eq_zero.1 h0
  · exact hw k hk
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
theorem card_pos_le (d x : Fin r → ℝ) (N : Matrix (Fin r) (Fin r) ℂ)
    (h : Nᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * N = Matrix.diagonal fun i => (x i : ℂ)) :
    Fintype.card {i // 0 < x i} ≤ Fintype.card {i // 0 < d i} := by
  classical
  have key : ∀ w : Fin r → ℂ, ∑ k, d k * Complex.normSq ((N *ᵥ w) k) = ∑ k, x k * Complex.normSq (w k) := by
    intro w
    have e1 := form_diagonal d (N *ᵥ w)
    have e2 := form_diagonal x w
    have e3 : star (N *ᵥ w) ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ (N *ᵥ w)) =
        star w ⬝ᵥ (Matrix.diagonal (fun i => (x i : ℂ)) *ᵥ w) := by
      rw [← h]
      simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
    exact_mod_cast e1.symm.trans (e3.trans e2)
  have li : ∀ p : Fin r → Prop, LinearIndependent ℂ (fun i : {i // p i} => (Pi.single i.1 1 : Fin r → ℂ)) := by
    intro p
    have := (Pi.basisFun ℂ (Fin r)).linearIndependent.comp (Subtype.val : {i // p i} → Fin r) Subtype.val_injective
    simpa [Function.comp_def] using this
  have hv : LinearIndependent ℂ (Matrix.mulVecLin N ∘ fun i : {i // 0 < x i} => (Pi.single i.1 1 : Fin r → ℂ)) := by
    refine (li _).map ?_
    rw [Submodule.disjoint_def]
    intro w hw hk
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hk
    refine eq_zero_of_sum_weighted_normSq_nonpos x w (eq_zero_of_mem_span_single_of_not _ w hw) ?_
    rw [← key, hk]
    simp
  have hvw : Disjoint (Submodule.span ℂ (Set.range (Matrix.mulVecLin N ∘ fun i : {i // 0 < x i} => (Pi.single i.1 1 : Fin r → ℂ))))
      (Submodule.span ℂ (Set.range fun j : {j // ¬ 0 < d j} => (Pi.single j.1 1 : Fin r → ℂ))) := by
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    rw [Set.range_comp, Submodule.span_image, Submodule.mem_map] at hz1
    obtain ⟨w, hw, rfl⟩ := hz1
    have hsupp := eq_zero_of_mem_span_single_of_not _ _ hz2
    rw [Matrix.mulVecLin_apply] at hsupp ⊢
    have hle : ∑ k, d k * Complex.normSq ((N *ᵥ w) k) ≤ 0 := by
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : 0 < d k
      · rw [hsupp k (not_not.2 hk), map_zero, mul_zero]
      · exact mul_nonpos_iff.2 (Or.inr ⟨not_lt.1 hk, Complex.normSq_nonneg _⟩)
    rw [key] at hle
    rw [eq_zero_of_sum_weighted_normSq_nonpos x w (eq_zero_of_mem_span_single_of_not _ w hw) hle, Matrix.mulVec_zero]
  have hli := LinearIndependent.sum_type hv (li fun j => ¬ 0 < d j) hvw
  have hc := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Module.finrank_fin_fun] at hc
  have h1 := Fintype.card_subtype_compl (fun j => 0 < d j)
  have h2 := Fintype.card_subtype_le (fun j => 0 < d j)
  simp only [Fintype.card_fin] at h1 h2
  omega
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Mat
variable {r : ℕ}
theorem exists_perm (ε : Fin r → Bool) (x : Fin r → ℝ) (hx : ∀ i, x i ≠ 0) (N : Matrix (Fin r) (Fin r) ℂ)
    (h : Nᴴ * Formalism.REAL.Jm ε * N = Matrix.diagonal fun i => (x i : ℂ)) :
    ∃ y : Equiv.Perm (Fin r), ε ∘ y = fun i => decide (0 < x i) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, s = fun i => if ε i then 1 else -1 := ⟨_, rfl⟩
  have hsε : ∀ j, 0 < s j ↔ ε j = true := by
    intro j; cases hj : ε j <;> simp [hs, hj]
  have hs0 : ∀ j, s j ≠ 0 := by
    intro j; cases hj : ε j <;> simp [hs, hj]
  have hJ : Formalism.REAL.Jm ε = Matrix.diagonal (fun i => (s i : ℂ)) := by
    unfold Formalism.REAL.Jm
    congr 1
    funext i
    cases hi : ε i <;> simp [hs, hi]
  rw [hJ] at h
  have hneg : Nᴴ * Matrix.diagonal (fun i => ((-s i : ℝ) : ℂ)) * N = Matrix.diagonal fun i => ((-x i : ℝ) : ℂ) := by
    have hd : ∀ v : Fin r → ℝ, Matrix.diagonal (fun i => ((-v i : ℝ) : ℂ)) = -Matrix.diagonal (fun i => (v i : ℂ)) := by
      intro v; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    rw [hd, hd, Matrix.mul_neg, Matrix.neg_mul, h]
  have c1 := card_pos_le s x N h
  have c2 := card_pos_le (fun i => -s i) (fun i => -x i) N hneg
  have compl : ∀ v : Fin r → ℝ, (∀ i, v i ≠ 0) →
      Fintype.card {i // 0 < -v i} = r - Fintype.card {i // 0 < v i} := by
    intro v hv
    have hc := Fintype.card_subtype_compl (fun i => 0 < v i)
    simp only [Fintype.card_fin] at hc
    rw [← hc]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨fun h1 h2 => by linarith [neg_pos.1 h1], fun h1 => neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) (hv i))⟩)
  rw [compl s hs0, compl x hx] at c2
  have b1 := Fintype.card_subtype_le (fun i => 0 < s i)
  have b2 := Fintype.card_subtype_le (fun i => 0 < x i)
  simp only [Fintype.card_fin] at b1 b2
  have hAB : Fintype.card {i // 0 < x i} = Fintype.card {i // 0 < s i} := by omega
  have e1 : {i // 0 < x i} ≃ {j // 0 < s j} := Fintype.equivOfCardEq hAB
  have e2 : {i // ¬ 0 < x i} ≃ {j // ¬ 0 < s j} := by
    apply Fintype.equivOfCardEq
    clear c1 c2 compl b1 b2 hneg h hJ hs0 hsε hs e1
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    exact congrArg _ hAB
  clear c1 c2 compl b1 b2 hneg h hJ hs0 hs hAB
  refine ⟨Equiv.subtypeCongr e1 e2, funext fun i => ?_⟩
  show ε (Equiv.subtypeCongr e1 e2 i) = decide (0 < x i)
  by_cases h0 : 0 < x i
  · have hy : Equiv.subtypeCongr e1 e2 i = (e1 ⟨i, h0⟩ : Fin r) := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_pos (p := fun j => 0 < x j) (a := i) h0]
      rfl
    rw [hy, decide_eq_true h0]
    simpa [hsε] using (e1 ⟨i, h0⟩).2
  · have hy : Equiv.subtypeCongr e1 e2 i = (e2 ⟨i, h0⟩ : Fin r) := by
      simp only [Equiv.subtypeCongr, Equiv.trans_apply]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun j => 0 < x j) (a := i) h0]
      rfl
    rw [hy, decide_eq_false h0]
    simpa [hsε] using (e2 ⟨i, h0⟩).2
end Mat
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
private theorem Psi_inv_units_eq_inv (u : (w.Completion ⊗[F] Fld P)ˣ) (i : Fin r) :
    Ψ ((u⁻¹ : (w.Completion ⊗[F] Fld P)ˣ) : w.Completion ⊗[F] Fld P) i = (Ψ (u : w.Completion ⊗[F] Fld P) i)⁻¹ := by
  have h2 := congrArg (fun z => Ψ z i) u.mul_inv
  simp only [map_mul, Pi.mul_apply, map_one, Pi.one_apply] at h2
  exact eq_inv_of_mul_eq_one_right h2
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
private theorem Psi_units_ne_zero (u : (w.Completion ⊗[F] Fld P)ˣ) (i : Fin r) :
    Ψ (u : w.Completion ⊗[F] Fld P) i ≠ 0 := by
  intro h0
  have h2 := congrArg (fun z => Ψ z i) u.mul_inv
  simp only [map_mul, Pi.mul_apply, h0, zero_mul, map_one, Pi.one_apply] at h2
  exact zero_ne_one h2
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
section Bridge
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
  {P : PPol σ r} {w : InfinitePlace F} {τ : EmbOver E w} {J : Matrix (Fin r) (Fin r) E}
  {Ψ : w.Completion ⊗[F] Fld P ≃+* (Fin r → ℂ)}
theorem mk_eq_iff_sign (h1 : ∀ y i, Ψ (sigR w.Completion (star' P) y) i = conj (Ψ y i))
    (x x' : plusUnits P w.Completion) : (QuotientGroup.mk x : Cls P w.Completion) = QuotientGroup.mk x' ↔
      ∀ i, 0 < (Ψ x.1.1 i).re ↔ 0 < (Ψ x'.1.1 i).re := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, norms, MonoidHom.mem_range]
  simp only [MonoidHom.mul_apply, MonoidHom.id_apply, Subgroup.coe_mul, Subgroup.coe_inv]
  constructor
  · rintro ⟨c, hc⟩ i
    have hv : (c : w.Completion ⊗[F] Fld P) * sigR w.Completion (star' P) c =
        ((x.1⁻¹ : (w.Completion ⊗[F] Fld P)ˣ) : w.Completion ⊗[F] Fld P) * x'.1.1 := by
      have h0 := congrArg Units.val hc
      simpa using h0
    have hv2 := congrArg (fun z => Ψ z i) hv
    simp only [map_mul, Pi.mul_apply, h1, Psi_inv_units_eq_inv] at hv2
    obtain ⟨hxr, hx0⟩ := plus_real h1 x i
    obtain ⟨hyr, -⟩ := plus_real h1 x' i
    rw [Complex.mul_conj, ← hxr, ← hyr] at hv2
    have hn : Complex.normSq (Ψ (c : w.Completion ⊗[F] Fld P) i) = (Ψ x.1.1 i).re⁻¹ * (Ψ x'.1.1 i).re := by
      exact_mod_cast hv2
    have hpos : 0 < (Ψ x.1.1 i).re⁻¹ * (Ψ x'.1.1 i).re := by
      rw [← hn]
      exact Complex.normSq_pos.2 (Psi_units_ne_zero (Ψ := Ψ) c i)
    rcases mul_pos_iff.mp hpos with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨fun _ => hb, fun _ => inv_pos.mp ha⟩
    · constructor
      · intro h
        exact absurd (inv_pos.mpr h) (not_lt.mpr ha.le)
      · intro h
        exact absurd h (not_lt.mpr hb.le)
  · intro hs
    have hq : ∀ i, 0 < (Ψ x.1.1 i).re⁻¹ * (Ψ x'.1.1 i).re := by
      intro i
      have ha := (plus_real h1 x i).2
      have hb := (plus_real h1 x' i).2
      rcases lt_or_gt_of_ne ha with ha' | ha'
      · have hb' : (Ψ x'.1.1 i).re < 0 := by
          rcases lt_or_gt_of_ne hb with hb' | hb'
          · exact hb'
          · exact absurd ((hs i).2 hb') (not_lt.mpr ha'.le)
        exact mul_pos_of_neg_of_neg (inv_lt_zero.mpr ha') hb'
      · exact mul_pos (inv_pos.mpr ha') ((hs i).1 ha')
    set v : Fin r → ℂ := fun i => ((Real.sqrt ((Ψ x.1.1 i).re⁻¹ * (Ψ x'.1.1 i).re) : ℝ) : ℂ) with hvdef
    have hv0 : ∀ i, v i ≠ 0 := by
      intro i
      simp only [hvdef, ne_eq, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.2 (hq i)).ne'
    refine ⟨Units.map (Ψ.symm : (Fin r → ℂ) →* w.Completion ⊗[F] Fld P) ⟨v, fun i => (v i)⁻¹, ?_, ?_⟩, Units.ext ?_⟩
    · funext i
      simp [hv0 i]
    · funext i
      simp [hv0 i]
    apply Ψ.injective
    funext i
    obtain ⟨hxr, -⟩ := plus_real h1 x i
    obtain ⟨hyr, -⟩ := plus_real h1 x' i
    change Ψ (Ψ.symm v * sigR w.Completion (star' P) (Ψ.symm v)) i =
      Ψ (((x.1⁻¹ : (w.Completion ⊗[F] Fld P)ˣ) : w.Completion ⊗[F] Fld P) * x'.1.1) i
    rw [map_mul, Pi.mul_apply, map_mul, Pi.mul_apply, h1, RingEquiv.apply_symm_apply, Psi_inv_units_eq_inv, ← hxr,
      ← hyr]
    simp only [hvdef]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hq i).le, Complex.ofReal_mul,
      Complex.ofReal_inv]
end Bridge
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TrEll.RealClasses
theorem real_classes : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (P : PPol D.sp.cm.sig V.rank) (ρ : D.what₂.Tau), CompactSpace (Tor P (placeOf D ρ).Completion) → ∀ WK : Subgroup (Equiv.Perm (Fin V.rank)), (∀ w, w ∈ WK ↔ w ∈ GlobalTheory.HCChar.compactWeyl (M.ε ρ)) → ∃ (T : Finset (Equiv.Perm (Fin V.rank))) (b : XSet P (placeOf D ρ).Completion V.gram ≃ T), Function.Bijective (fun p : WK × T => ((p.2 : Equiv.Perm (Fin V.rank)))⁻¹ * (p.1 : Equiv.Perm (Fin V.rank))) ∧ ∀ (q : XSet P (placeOf D ρ).Completion V.gram) (γ : GArch D.sp.cm.sig V.gram (placeOf D ρ)), HasCls P (placeOf D ρ).Completion V.gram γ q.1 → ∃ g, frameMat M ρ (g * γ * g⁻¹) = Matrix.diagonal fun i => cxRoots (embOverOf D ρ).1 P ((b q : Equiv.Perm (Fin V.rank))⁻¹ i) := by
  intro D V S M P ρ hT WK hW
  classical
  have hc := GlobalTheory.AdelicU.isCMExt_host D
  obtain ⟨Ψ, h1, h2, hα, h4, -, -⟩ :=
    GlobalTheory.T.compact_unitaryTorus_real_place_tensor_eq_complex_pow D.host.F D.host.E D.sp.cm.sig hc V.rank P (placeOf D ρ) (embOverOf D ρ) hT
  have hfr := M.fr_gram ρ
  have hgram : gramAt D V ρ = V.gram.map (embOverOf D ρ).1 := rfl
  have hFu : IsUnit (M.fr ρ).det := (Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit ρ)
  obtain ⟨sg, hsg⟩ : ∃ sg : XSet P (placeOf D ρ).Completion V.gram → Fin V.rank → Bool,
      ∀ q i, sg q i = decide (0 < (Ψ (Quotient.out q.1).1.1 i).re) := ⟨fun q i => _, fun _ _ => rfl⟩
  have hsign : ∀ (q : XSet P (placeOf D ρ).Completion V.gram) (x : plusUnits P (placeOf D ρ).Completion),
      (QuotientGroup.mk x : Cls P (placeOf D ρ).Completion) = q.1 → sg q = fun i => decide (0 < (Ψ x.1.1 i).re) := by
    intro q x hx
    funext i
    rw [hsg]
    exact decide_eq_decide.2 ((mk_eq_iff_sign h1 _ _).1 ((Quotient.out_eq q.1).trans hx.symm) i)

  have hframe : ∀ (x : plusUnits P (placeOf D ρ).Completion) (N : Matrix (Fin V.rank) (Fin V.rank) ℂ),
      Nᴴ * V.gram.map (embOverOf D ρ).1 * N = Matrix.diagonal (Ψ x.1.1) →
      (M.fr ρ * N)ᴴ * Formalism.REAL.Jm (M.ε ρ) * (M.fr ρ * N) = Matrix.diagonal fun i => ((Ψ x.1.1 i).re : ℂ) := by
    intro x N hN
    have hd : Matrix.diagonal (Ψ x.1.1) = Matrix.diagonal fun i => ((Ψ x.1.1 i).re : ℂ) := by
      congr 1
      funext i
      exact ((plus_real h1 x i).1).symm
    rw [← hd, ← hN, ← hgram, ← hfr, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hA : ∀ q : XSet P (placeOf D ρ).Completion V.gram, ∃ y : Equiv.Perm (Fin V.rank), M.ε ρ ∘ y = sg q := by
    intro q
    obtain ⟨x, φ, hxq, hiso⟩ := q.2
    obtain ⟨N, hN1, -⟩ := exists_matrix hc h1 h2 h4 hiso
    obtain ⟨y, hy⟩ := exists_perm (M.ε ρ) (fun i => (Ψ x.1.1 i).re) (fun i => (plus_real h1 x i).2) _
      (hframe x N hN1)
    exact ⟨y, hy.trans (hsign q x hxq).symm⟩
  have hPu : ∀ y : Equiv.Perm (Fin V.rank), IsUnit (permM y).det := by
    intro y
    have e := congrArg Matrix.det (conjTranspose_permM_mul y)
    rw [Matrix.det_mul, Matrix.det_one] at e
    exact ⟨⟨_, _, (mul_comm _ _).trans e, e⟩, rfl⟩
  have hB : ∀ y : Equiv.Perm (Fin V.rank), ∃ q, sg q = M.ε ρ ∘ y := by
    intro y
    have hu : IsUnit (fun i => if M.ε ρ (y i) then (1 : ℂ) else -1) :=
      Pi.isUnit_iff.2 fun i => by by_cases h : M.ε ρ (y i) <;> simp [h, isUnit_iff_ne_zero]
    have hu' : IsUnit (Ψ.symm fun i => if M.ε ρ (y i) then (1 : ℂ) else -1) :=
      (isUnit_map_iff Ψ _).1 (by rw [RingEquiv.apply_symm_apply]; exact hu)
    obtain ⟨xP, hxP⟩ : ∃ xP : plusUnits P (placeOf D ρ).Completion,
        Ψ xP.1.1 = fun i => if M.ε ρ (y i) then (1 : ℂ) else -1 := by
      refine ⟨⟨hu'.unit, ?_⟩, by simp⟩
      ext1
      show sigR (placeOf D ρ).Completion (star' P) (Ψ.symm fun i => if M.ε ρ (y i) then (1 : ℂ) else -1) =
        Ψ.symm fun i => if M.ε ρ (y i) then (1 : ℂ) else -1
      apply Ψ.injective
      funext i
      rw [h1, RingEquiv.apply_symm_apply]
      by_cases h : M.ε ρ (y i) <;> simp [h]
    have hi : M.fr ρ * (M.fr ρ)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hFu
    have hi' : ((M.fr ρ)⁻¹)ᴴ * (M.fr ρ)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hi, Matrix.conjTranspose_one]
    have e : ((M.fr ρ)⁻¹ * permM y)ᴴ * V.gram.map (embOverOf D ρ).1 * ((M.fr ρ)⁻¹ * permM y) =
        Matrix.diagonal (Ψ xP.1.1) := by
      rw [hxP, ← hgram, ← hfr, Matrix.conjTranspose_mul]
      calc (permM y)ᴴ * ((M.fr ρ)⁻¹)ᴴ * ((M.fr ρ)ᴴ * Formalism.REAL.Jm (M.ε ρ) * M.fr ρ) * ((M.fr ρ)⁻¹ * permM y)
          = (permM y)ᴴ * (((M.fr ρ)⁻¹)ᴴ * (M.fr ρ)ᴴ) * Formalism.REAL.Jm (M.ε ρ) * (M.fr ρ * (M.fr ρ)⁻¹) * permM y := by
            simp only [Matrix.mul_assoc]
        _ = (permM y)ᴴ * Formalism.REAL.Jm (M.ε ρ) * permM y := by rw [hi, hi', Matrix.mul_one, Matrix.mul_one]
        _ = Formalism.REAL.Jm (M.ε ρ ∘ y) := permM_gram _ _
        _ = _ := rfl
    have hNu : IsUnit ((M.fr ρ)⁻¹ * permM y).det := by
      rw [Matrix.det_mul]
      exact (Matrix.isUnit_nonsing_inv_det _ hFu).mul (hPu y)
    obtain ⟨φ0, hφ0⟩ := exists_isIsom hc h1 h2 h4 xP.1.1 _ hNu e
    refine ⟨⟨QuotientGroup.mk xP, xP, φ0, rfl, hφ0⟩, ?_⟩
    rw [hsign _ xP rfl, hxP]
    funext i
    by_cases h : M.ε ρ (y i) <;> simp [h]
  have hinj : Function.Injective sg := by
    intro q q' hq
    apply Subtype.ext
    have e := (mk_eq_iff_sign h1 (Quotient.out q.1) (Quotient.out q'.1)).2 fun i =>
      decide_eq_decide.1 (by rw [← hsg, ← hsg, hq])
    exact (Quotient.out_eq q.1).symm.trans (e.trans (Quotient.out_eq q'.1))
  have hW' : ∀ w, w ∈ WK ↔ M.ε ρ ∘ w = M.ε ρ := fun w => (hW w).trans (by simp [GlobalTheory.HCChar.compactWeyl])
  obtain ⟨T, b, hbij, hb⟩ := exists_reps (M.ε ρ) WK hW' sg hinj hA hB
  refine ⟨T, b, hbij, ?_⟩
  intro q γ hγ
  obtain ⟨x, φ, hiso, hxq, rfl⟩ := hγ
  obtain ⟨N, hN1, hN2⟩ := exists_matrix hc h1 h2 h4 hiso
  have hy : M.ε ρ ∘ (b q : Equiv.Perm (Fin V.rank)) = fun i => decide (0 < (Ψ x.1.1 i).re) :=
    (hb q).trans (hsign q x hxq)
  have hm : frameMat M ρ (gam hiso) * (M.fr ρ * N) =
      (M.fr ρ * N) * Matrix.diagonal (cxRoots (embOverOf D ρ).1 P) := by
    have hfm : frameMat M ρ (gam hiso) =
        M.fr ρ * archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * (M.fr ρ)⁻¹ := rfl
    rw [hfm, ← hα]
    calc M.fr ρ * archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * (M.fr ρ)⁻¹ * (M.fr ρ * N)
        = M.fr ρ * archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * ((M.fr ρ)⁻¹ * M.fr ρ) * N := by
          simp only [Matrix.mul_assoc]
      _ = M.fr ρ * (archMat D.sp.cm.sig V.gram (embOverOf D ρ) (gam hiso) * N) := by
          rw [Matrix.nonsing_inv_mul _ hFu, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [hN2, Matrix.mul_assoc]
  obtain ⟨G, hG, hGm⟩ := exists_conj_diag (M.ε ρ) (fun i => (Ψ x.1.1 i).re) (fun i => (plus_real h1 x i).2) _
    (hframe x N hN1) (b q) hy _ _ hm
  obtain ⟨g, hg⟩ := exists_frameMat_eq M ρ hG
  refine ⟨g, ?_⟩
  have hinv : G * frameMat M ρ g⁻¹ = 1 := by
    rw [← hg, ← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, hg, hGm, Matrix.mul_assoc, hinv, Matrix.mul_one]
end GlobalTheory.TrEll.RealClasses
end
end
section
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.real_place_compact_torus_classes_compactWeyl_cosets : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (P : PPol D.sp.cm.sig V.rank) (ρ : D.what₂.Tau), CompactSpace (Tor P (placeOf D ρ).Completion) → ∀ WK : Subgroup (Equiv.Perm (Fin V.rank)), (∀ w, w ∈ WK ↔ w ∈ GlobalTheory.HCChar.compactWeyl (M.ε ρ)) → ∃ (T : Finset (Equiv.Perm (Fin V.rank))) (b : XSet P (placeOf D ρ).Completion V.gram ≃ T), Function.Bijective (fun p : WK × T => ((p.2 : Equiv.Perm (Fin V.rank)))⁻¹ * (p.1 : Equiv.Perm (Fin V.rank))) ∧ ∀ (q : XSet P (placeOf D ρ).Completion V.gram) (γ : GArch D.sp.cm.sig V.gram (placeOf D ρ)), HasCls P (placeOf D ρ).Completion V.gram γ q.1 → ∃ g, frameMat M ρ (g * γ * g⁻¹) = Matrix.diagonal fun i => cxRoots (embOverOf D ρ).1 P ((b q : Equiv.Perm (Fin V.rank))⁻¹ i) := by
  first | exact @GlobalTheory.TrEll.RealClasses.real_classes | exact GlobalTheory.TrEll.RealClasses.real_classes | (intros; apply GlobalTheory.TrEll.RealClasses.real_classes <;> assumption)
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
noncomputable section
namespace GlobalTheory.RealSigns
theorem signs_real : ∀ {D : D7} (V : HSp D) {S : D.what₂.Tau → SPar} (M : DSModel V S) (ρ : D.what₂.Tau)
    (P : PPol D.sp.cm.sig V.rank), CompactSpace (Tor P (placeOf D ρ).Completion) →
    (XSet P (placeOf D ρ).Completion V.gram).Finite ∧
      ∃ (y : XSet P (placeOf D ρ).Completion V.gram → Equiv.Perm (Fin V.rank))
        (θ : XSet P (placeOf D ρ).Completion V.gram → Fin V.rank → ℝ),
        Function.Bijective (fun p : compactWeyl (M.ε ρ) × XSet P (placeOf D ρ).Completion V.gram =>
          (y p.2)⁻¹ * p.1.1) ∧
        (∀ q a, Complex.exp (θ q a * Complex.I) = cxRoots (embOverOf D ρ).1 P ((y q)⁻¹ a)) ∧
        ∀ q, ∃ g : GArch D.sp.cm.sig V.gram (placeOf D ρ), frameMat M ρ (g⁻¹ * gam q.2.choose_spec.choose_spec.2 * g) =
          Matrix.diagonal fun a => Complex.exp (θ q a * Complex.I) :=
  of_cosets GlobalTheory.T.real_place_compact_torus_classes_compactWeyl_cosets
end GlobalTheory.RealSigns
end
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.compactRealPlace_torusClasses_signVectors : ∀ {D : D7} (V : HSp D) {S : D.what₂.Tau → SPar} (M : DSModel V S) (ρ : D.what₂.Tau)
    (P : PPol D.sp.cm.sig V.rank), CompactSpace (Tor P (placeOf D ρ).Completion) →
    (XSet P (placeOf D ρ).Completion V.gram).Finite ∧
      ∃ (y : XSet P (placeOf D ρ).Completion V.gram → Equiv.Perm (Fin V.rank))
        (θ : XSet P (placeOf D ρ).Completion V.gram → Fin V.rank → ℝ),
        Function.Bijective (fun p : compactWeyl (M.ε ρ) × XSet P (placeOf D ρ).Completion V.gram =>
          (y p.2)⁻¹ * p.1.1) ∧
        (∀ q a, Complex.exp (θ q a * Complex.I) = cxRoots (embOverOf D ρ).1 P ((y q)⁻¹ a)) ∧
        ∀ q, ∃ g : GArch D.sp.cm.sig V.gram (placeOf D ρ), frameMat M ρ (g⁻¹ * gam q.2.choose_spec.choose_spec.2 * g) =
          Matrix.diagonal fun a => Complex.exp (θ q a * Complex.I) := by
  first | exact @GlobalTheory.RealSigns.signs_real | exact GlobalTheory.RealSigns.signs_real | (intros; apply GlobalTheory.RealSigns.signs_real <;> assumption)
end
section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.HCChar GlobalTheory.Published
open scoped ComplexConjugate TensorProduct
namespace GlobalTheory.TrMult
set_option maxHeartbeats 1000000
theorem realStable_of_harishChandra (hHC : HarishChandraCharacters) : RealStable := by
  intro D V lam S M μa fa hodd hlam hM hμa hfa P ρ dt hdt
  have hf := hfa ρ
  have := (M.ds ρ).1
  have := hμa (placeOf D ρ)
  have hl : Formalism.QuantumDeterminants.IsHCParam (M.lam ρ) := by
    obtain ⟨k, hk⟩ := hodd
    refine ⟨fun a b hab => ?_, fun a => ⟨lam ρ a - k, ?_⟩⟩
    · rw [hM, hM]; exact_mod_cast hlam ρ hab
    · rw [hM, hk]; push_cast; ring
  rw [Phi, PhiReal]
  split_ifs with hc
  · obtain ⟨hfin, y, θ, hbij, hexp, hconj⟩ := GlobalTheory.T.compactRealPlace_torusClasses_signVectors V M ρ P hc
    have hval : ∀ q : XSet P (placeOf D ρ).Completion V.gram, orbCls (J := V.gram) (μa (placeOf D ρ)) dt (fa (placeOf D ρ)) q =
        conj (dsChar (M.ε ρ) (M.lam ρ) (θ q)) / (dt.real univ : ℂ) := by
      intro q
      obtain ⟨hH, hR, hvol, hcpt⟩ := GlobalTheory.T.centralizer_torusEllipticElement_realPlace V P ρ dt q.2.choose_spec.choose_spec.2
      obtain ⟨g, hg⟩ := hconj q
      have := GlobalTheory.T.pseudo_coefficient_regular_character hHC.2.1 M ρ (μa (placeOf D ρ)) (fa (placeOf D ρ)) hl hf _
        (GlobalTheory.T.isRegularSemisimple_torusEllipticElement_realPlace V P ρ q.2.choose_spec.choose_spec.2) (hcpt.2 hc) g (θ q) hg (centMeas _ dt)
      rw [orbCls, this.orbInt_eq, hvol]
    have : Finite (XSet P (placeOf D ρ).Completion V.gram) := hfin.to_subtype
    have hlam' : M.lam ρ = fun a => ((lam ρ a : ℤ) : ℝ) := funext (hM ρ)
    have hinj : Function.Injective (cxRoots (embOverOf D ρ).1 P) := by
      have := P.2.2.1.separable.map (f := (embOverOf D ρ).1)
      rw [cxRoots_spec] at this
      exact Polynomial.separable_prod_X_sub_C_iff.1 this
    have h2 := GlobalTheory.T.finsum_discreteSeriesCharacter_eq_weylCharacter V.rank (M.ε ρ) (lam ρ) (cxRoots (embOverOf D ρ).1 P) _ y θ hodd hinj hbij hexp
    rw [finsum_congr hval, hlam', ← h2]
    have := Fintype.ofFinite (XSet P (placeOf D ρ).Completion V.gram)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div]
  · refine (finsum_congr fun q => ?_).trans finsum_zero
    obtain ⟨hH, hR, hvol, hcpt⟩ := GlobalTheory.T.centralizer_torusEllipticElement_realPlace V P ρ dt q.2.choose_spec.choose_spec.2
    exact (hf.orb_noncompact _ (GlobalTheory.T.isRegularSemisimple_torusEllipticElement_realPlace V P ρ q.2.choose_spec.choose_spec.2) (mt hcpt.1 hc) _).orbInt_eq
end GlobalTheory.TrMult
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.Published.HarishChandraCharacters → RealStable := by
  first | exact @GlobalTheory.TrMult.realStable_of_harishChandra | exact GlobalTheory.TrMult.realStable_of_harishChandra | (intros; apply GlobalTheory.TrMult.realStable_of_harishChandra <;> assumption)
