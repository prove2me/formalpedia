-- Prove2me | solution 1 for GlobalTheory.sym_and_linearisation_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:33:11.691388+00:00
-- url     : https://prove2.me/submissions/c3b8ddf7-3cc3-41ed-977a-c98c8d17f525

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_c2.hex_32.Thm_GlobalTheory_OddLinearisation_unit_eq_one_of_dense
import Theorems.hex_52.hex_03.Thm_GlobalTheory_OddLinearisation_one_comm
import Theorems.hex_ad.hex_ab.Thm_GlobalTheory_OddLinearisation_fibre_sym
import Theorems.hex_d1.hex_79.Thm_GlobalTheory_OddLinearisation_fibre_lifts
import Theorems.hex_3d.hex_da.Thm_GlobalTheory_OddLinearisation_comp_transl
import Theorems.hex_84.hex_29.Thm_GlobalTheory_OddLinearisation_hasGen_sq
import Theorems.hex_c4.hex_e3.Thm_GlobalTheory_OddLinearisation_exists_cocycle_sq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_19.hex_10.Thm_GlobalTheory_KerPow_hasGen_of_trivial
import Theorems.hex_52.hex_52.Thm_GlobalTheory_KerPow_pull_iff
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_9c.hex_1c.Thm_GlobalTheory_T_seesaw_rigidified_lineBundle_dense_fibres
import Theorems.hex_8d.hex_97.Thm_GlobalTheory_ThetaSplit_transl_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory
open KerPow ThetaSplit OddLinearisation
namespace GlobalTheory
theorem _root_.solution : Out.Laws → ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (A : Over (Sp R)) [GrpObj A] (m : ℕ) (M : LB A.left) (Sg : Set (Sp R)) (C : Type) [CommGroup C] (i : C →* (𝟙_ (Over (Sp R)) ⟶ A)), IsAbelianScheme A → Odd m → IsUnit (m : R) → M.IsLB → Out.Rigidified A M → Out.RelAmple A M → Dense Sg → (∀ c, i c ^ m = 1) → (∀ p ∈ Sg, ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (x : Sp K ⟶ Sp R) (Pl : Out.PolAV (Sp K)) (φ : Pl.A.left ⟶ A.left), p ∈ Set.range x ∧ IsGrpPullback Pl.A A x φ ∧ LBIso (lbPow Pl.L (m ^ 2)) (M.pull φ)) → Out.Sym A M ∧ ∃ u : ∀ c, LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 A.left, ((toUnit A ≫ i c) * 𝟙 A).left] ![1, -1]), (∀ c, (u c).IsGen) ∧ ∀ c c', LB.Gen.Corr M _ _ _ _ (u (c * c')) (LB.mulGen M _ _ _ _ (u c) (LB.pullGen M _ _ (u c') ((toUnit A ≫ i c) * 𝟙 A).left)) := by
  intro hlaw R _ _ _ A _ m M Sg C _ i hA hm _ hM _ hample hd htor hfib
  have := hA.comm
  have hG := hlaw.globalFns
  have eo : eSec A ≫ (1 : A ⟶ A).left = eSec A := by
    show η[A].left ≫ _ = η[A].left
    rw [← Over.comp_left, MonObj.comp_one, Hom.one_def]; simp
  have see : ∀ (ψ : Fin 2 → (A.left ⟶ A.left)),
      (∀ (K : Type) [Field K] (x : Sp K ⟶ Sp R) (P : Out.PolAV (Sp K)) (φ : P.A.left ⟶ A.left),
        IsGrpPullback P.A A x φ → LBIso (lbPow P.L (m ^ 2)) (M.pull φ) →
        HasGen M (fun k => φ ≫ ψ k) ![1, -1]) →
      HasGen M (K := Fin 4) ![ψ 0, ψ 1, (1 : A ⟶ A).left ≫ ψ 0, (1 : A ⟶ A).left ≫ ψ 1] ![1, -1, -1, 1] := by
    intro ψ H
    refine GlobalTheory.T.seesaw_rigidified_lineBundle_dense_fibres R A M _ Sg hA hM hample (DVR.linComb_isLB M hM _ _) hd
      ((pull_iff _ _ _).2 (hasGen_of_trivial hM fun U _ h => ?_)) fun p hp => ?_
    · simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← Category.assoc, eo]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_one]
      module
    · obtain ⟨K, _, _, x, P, φ, hx, hp, hw⟩ := hfib p hp
      refine ⟨K, inferInstance, x, _, φ, P.A.hom, hx, hp.1, (pull_iff _ _ _).2 ((H K x P φ hp hw).comb hM
        ((H K x P φ hp hw).pull (1 : P.A ⟶ P.A).left fun _ => rfl) fun U _ h => ?_)⟩
      simp only [Fin.prod_univ_two, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        ← Category.assoc, one_comm hp]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow, ofMul_inv]
      module
  have hν : ∀ g : A ⟶ A, HasGen M (K := Fin 2) (fun k => (![g, g⁻¹] k).left) ![1, -1] := fun g => by
    have H := see (fun k => (![𝟙 A, (𝟙 A)⁻¹] k).left) fun K _ x P φ hp hw => by
      have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      exact fibre_sym hM P hp hw
    refine (H.pull g.left fun _ => rfl).comb hM (hasGen_of_trivial (K := Fin 0) (φ := ![]) (ε := ![]) hM
      fun U _ h => by simp) fun U _ h => ?_
    simp only [Fin.prod_univ_two, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← Over.comp_left, GrpObj.comp_inv, Category.comp_id, MonObj.comp_one, inv_one, Fin.prod_univ_zero]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow, ofMul_one]
    module
  have hN : ∀ h : 𝟙_ (Over (Sp R)) ⟶ A, h ^ m = 1 → ∀ g : A ⟶ A, HasGen M (K := Fin 4)
      (fun k => (![g, (toUnit A ≫ h) * g, 1, toUnit A ≫ h] k).left) ![1, -1, -1, 1] := fun h hh g => by
    have H := see ![𝟙 _, transl h] fun K _ x P φ hp hw => (fibre_lifts hG hlaw.mulPull hM P hp hw).1 h hh
    refine H.pull g.left fun k => ?_
    fin_cases k
    · exact Category.comp_id _
    · exact comp_transl g h
    · show g.left ≫ (1 : A ⟶ A).left ≫ 𝟙 _ = (1 : A ⟶ A).left
      rw [Category.comp_id, ← Over.comp_left, MonObj.comp_one]
    · show g.left ≫ (1 : A ⟶ A).left ≫ transl h = (toUnit A ≫ h).left
      rw [← Category.assoc, ← Over.comp_left, MonObj.comp_one, comp_transl, _root_.mul_one]
  obtain ⟨l, hl⟩ := hm
  have half : ∀ c, i (c ^ (l + 1)) * i (c ^ (l + 1)) = i c := fun c => by
    rw [map_pow, ← pow_add, show l + 1 + (l + 1) = m + 1 by omega, pow_succ, htor, _root_.one_mul]
  have lifts : ∀ c, HasGen M (K := Fin 2) ![𝟙 _, transl (i c)] ![1, -1] := fun c => by
    have H := hasGen_sq hM _ hν (hN _ (htor (c ^ (l + 1))))
    rw [← MonObj.comp_mul, half] at H
    refine (hN _ (htor c) (𝟙 A)).comb hM H fun U _ h => ?_
    simp only [Fin.prod_univ_two, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Over.id_left]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_zpow, ofMul_inv]
    module
  refine ⟨fun s => ⟨⊤, trivial, (hν (GrpObj.inv : A ⟶ A)).pull (A.hom ⁻¹ᵁ ⊤).ι fun k => ?_⟩, ?_⟩
  · fin_cases k
    · rfl
    · show _ ≫ ((GrpObj.inv : A ⟶ A)⁻¹).left = _
      rw [← Category.id_comp (GrpObj.inv : A ⟶ A)]
      exact (congrArg (fun q : A ⟶ A => (A.hom ⁻¹ᵁ ⊤).ι ≫ q.left) (inv_inv (𝟙 A))).trans (Category.comp_id _)
  obtain ⟨ν, hν'⟩ : HasGen M (K := Fin 2) ![𝟙 _, ((𝟙 A)⁻¹).left] ![1, -1] :=
    (hν (𝟙 A)).pull (𝟙 _) fun k => (Category.id_comp _).trans (by fin_cases k <;> rfl)
  choose f hf using lifts
  refine exists_cocycle_sq hG hA hM i (i.comp (powMonoidHom (l + 1))) half ν hν' (fun c => f (c ^ (l + 1)))
    (fun c => hf _) fun c c' r y J hJ => ?_
  suffices H : ∀ c c', val (f c) r y J * val (f c') (r ≫ transl (i c)) y J =
      val (f c') r y J * val (f c) (r ≫ transl (i c')) y J from H _ _
  intro c c'
  obtain ⟨κ, hκ⟩ := CommutatorPairing.exists_ratio hM (fun U _ h => by
      simp only [Fintype.prod_sum_type, Fin.prod_univ_two, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
        Matrix.cons_val_one, Category.comp_id, ← transl_mul, mul_comm (i c')]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_zpow]
      module) A.hom η[A].left (Over.w _) (hG _ A hA).2
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (hf c) (DVR.pullGen_isGen _ _ _ _ (hf c') (transl (i c))))
    (DVR.mulGen_isGen _ _ _ _ _ _ _ (hf c') (DVR.pullGen_isGen _ _ _ _ (hf c) (transl (i c'))))
  obtain rfl : κ = 1 := unit_eq_one_of_dense hd κ fun p hp => by
    obtain ⟨K, _, _, x, P, φ, ⟨z, hz⟩, hp, hw⟩ := hfib p hp
    refine ⟨_, x, z, hz, ?_⟩
    choose I hI using fun χ : Sp K ⟶ A.left => exists_chart hM (χ z)
    have hI : Good M z I := hI
    have e := hκ _ (η[P.A].left ≫ φ) z I hI
    have e' : (η[P.A].left ≫ φ) ≫ A.hom = x := by
      rw [Category.assoc, hp.1.w, ← Category.assoc, Over.w]; exact Category.id_comp _
    rw [val_mul hI, val_mul hI, val_pull hI, val_pull hI, e', (fibre_lifts hG hlaw.mulPull hM P hp hw).2 _ _
      (htor c) (htor c') _ _ (hf c) (hf c') _ _ z I hI] at e
    exact mul_eq_left.1 e.symm
  have e := hκ _ r y J hJ
  rwa [val_mul hJ, val_mul hJ, val_pull hJ, val_pull hJ, map_one, _root_.mul_one] at e
end GlobalTheory
