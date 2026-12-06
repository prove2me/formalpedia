-- Prove2me | solution 1 for GlobalTheory.T.exists_smallField_classFieldPieces
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:43:16.124915+00:00
-- url     : https://prove2.me/submissions/39d86736-18d4-4fd4-aed9-acb20c23dab6

import Mathlib
import Definitions.hex_14.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmallFieldClassFieldPieces
import Definitions.hex_03.hex_a2.Def_Formalism_LocalToGlobal_HilbertRowConditions_KaTiedIffKapDef
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_5c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmallFieldClassFieldPiecesStatement
import Theorems.hex_80.hex_14.Thm_GlobalTheory_DifferentBound_not_dvd_of_inertia
import Theorems.hex_d1.hex_ca.Thm_GlobalTheory_HilbertInClosure_finrank_div
import Theorems.hex_ef.hex_72.Thm_GlobalTheory_HilbertInClosure_hilbert_qb
import Theorems.hex_c4.hex_c0.Thm_GlobalTheory_HilbertInClosure_isAbelianGalois_iff
import Theorems.hex_75.hex_9e.Thm_GlobalTheory_HilbertInClosure_isRayField_qb
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_HilbertInClosure_numberField_qb
import Theorems.hex_dd.hex_3d.Thm_GlobalTheory_Mem_DiscRoot_discField_eq_torsionField
import Theorems.hex_73.hex_77.Thm_GlobalTheory_Mem_FieldsEx_isAlgebraic_of_torsionCoords_finite
import Theorems.hex_4a.hex_a7.Thm_GlobalTheory_Mem_FieldsEx_one_mem_pow
import Theorems.hex_9f.hex_fe.Thm_GlobalTheory_Mem_Fld_IsRayField_isRayFieldIn_restrictScalars
import Theorems.hex_36.hex_a3.Thm_GlobalTheory_Mem_Fld_adjoin_weberSet_one
import Theorems.hex_cb.hex_30.Thm_GlobalTheory_Mem_Fld_discField_le_iff
import Theorems.hex_4d.hex_96.Thm_GlobalTheory_Mem_Fld_hilbertField_eq
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_Mem_Fld_hilbertField_le_torsionField
import Theorems.hex_a2.hex_1f.Thm_GlobalTheory_Mem_Fld_kPsiField_eq
import Theorems.hex_7e.hex_63.Thm_GlobalTheory_Mem_Fld_pow_mem_powIdealElts
import Theorems.hex_c6.hex_4a.Thm_GlobalTheory_Mem_HD_mem_qb
import Theorems.hex_ae.hex_67.Thm_GlobalTheory_Mem_KPsiRam_sup_adjoin_roots
import Theorems.hex_ab.hex_d8.Thm_GlobalTheory_Mem_KPsiRam_typeNorm_mem
import Theorems.hex_63.hex_ec.Thm_GlobalTheory_Mem_Pre_g_cond
import Theorems.hex_e2.hex_fa.Thm_GlobalTheory_Mem_Pre_pde_cond
import Theorems.hex_e1.hex_0c.Thm_GlobalTheory_Mem_RayDiscr_natAbs_discr_dvd
import Theorems.hex_9a.hex_a5.Thm_GlobalTheory_Mem_TorsionDegree_finrank_adjoin_le
import Theorems.hex_ac.hex_7e.Thm_GlobalTheory_Mem_TorsionDegree_finrank_sup_adjoin
import Theorems.hex_58.hex_34.Thm_GlobalTheory_Mem_TorsionRam_exists_dvd_different
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_Mem_TorsionRam_exists_point
import Theorems.hex_22.hex_b4.Thm_GlobalTheory_Mem_TorsionRam_inv_natCast_mem
import Theorems.hex_c6.hex_6d.Thm_GlobalTheory_Mem_TorsionRam_isGalois
import Theorems.hex_f7.hex_ab.Thm_GlobalTheory_Mem_TorsionRam_torsion_inj
import Theorems.hex_08.hex_1c.Thm_GlobalTheory_Mem_TorsionRam_torsion_mem
import Theorems.hex_b0.hex_50.Thm_GlobalTheory_Mem_TorsionRam_valuation_eq_one
import Theorems.hex_d2.hex_ae.Thm_GlobalTheory_Mem_TorsionRam_valuation_sub_lt
import Theorems.hex_8f.hex_b5.Thm_GlobalTheory_Published_GlobalArtinReciprocity_rayClassFieldSt
import Theorems.hex_93.hex_35.Thm_GlobalTheory_Published_isTotallyComplex_of_sq_eq_neg
import Theorems.hex_80.hex_13.Thm_GlobalTheory_Published_sqrtNegNat_sq
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_SmallFieldPieces_abelOver_of_isAbelianGalois
import Theorems.hex_14.hex_38.Thm_GlobalTheory_SmallFieldPieces_coprime_discr
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_SmallFieldPieces_discr_qb
import Theorems.hex_0c.hex_01.Thm_GlobalTheory_SmallFieldPieces_exists_twelfth_root
import Theorems.hex_47.hex_19.Thm_GlobalTheory_SmallFieldPieces_finrank_qb
import Theorems.hex_ba.hex_a0.Thm_GlobalTheory_SmallFieldPieces_map_qb
import Theorems.hex_4a.hex_05.Thm_GlobalTheory_SmallFieldPieces_qb_eq_of_map
import Theorems.hex_6c.hex_a6.Thm_GlobalTheory_SmallFieldPieces_qb_imField
import Theorems.hex_47.hex_44.Thm_GlobalTheory_SmallFieldPieces_qb_mono
import Theorems.hex_03.hex_a6.Thm_GlobalTheory_SmallFieldPieces_squarefree_modulus
import Theorems.hex_fb.hex_b8.Thm_GlobalTheory_finite_torsionCoords
import Theorems.hex_c8.hex_da.Thm_GlobalTheory_isGalois_finrank_discr_adjoin_sqrt_neg_prime
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis
noncomputable section
section Defs
variable {E : Type} [Field E] [NumberField E]
end Defs
end
end GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.FieldsEx
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.KPsiRam
theorem prime_dvd_discr_iSup_kPsi : ∀ (P : Pre) (δ : FieldDat P),
    ∃ _ : NumberField ↥(⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j), ∀ p : ℕ, p.Prime →
      p ∣ (discr ↥(⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j)).natAbs → p ∣ classNumber P.host.E * (discr P.host.E).natAbs := by
  intro P δ
  let S : Set ℂ := {rootOne (classNumber P.host.E)} ∪ ⋃ j ∈ Set.Icc 1 P.R.m, ⋃ i,
    {z | z ^ δ.basis.h i = P.host.φ₀ (typeNorm P.host (P.R.sigW j).1 (P.R.sigW j).2 (δ.basis.γ i : P.host.E))}
  have hS : S.Finite := by
    refine (Set.finite_singleton _).union ((Set.finite_Icc _ _).biUnion fun j _ => Set.finite_iUnion fun i => ?_)
    refine Set.Finite.subset (Polynomial.nthRoots (δ.basis.h i) (P.host.φ₀
      (typeNorm P.host (P.R.sigW j).1 (P.R.sigW j).2 (δ.basis.γ i : P.host.E)))).toFinset.finite_toSet fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (δ.basis.h_pos i)]
    exact hz
  have hS' : ∀ z ∈ S, ∃ y ∈ powIdealElts P.host.E (classNumber P.host.E), z ^ classNumber P.host.E = P.host.φ₀ y := by
    rintro z (rfl | hz)
    · exact ⟨1, one_mem_pow, by
        rw [map_one]; exact (Complex.isPrimitiveRoot_exp _ (classNumber_ne_zero _)).pow_eq_one⟩
    · simp only [Set.mem_iUnion] at hz
      obtain ⟨j, -, i, hz⟩ := hz
      have hγ : (δ.basis.γ i : P.host.E) ∈ powIdealElts P.host.E (δ.basis.h i) :=
        ⟨(δ.basis.γ i).ne_zero, δ.basis.c i, by
          rw [← coe_toPrincipalIdeal, ← δ.basis.pow_eq i, Units.val_pow_eq_pow_val]; rfl⟩
      obtain ⟨k, hk⟩ : δ.basis.h i ∣ classNumber P.host.E := orderOf_dvd_card
      refine ⟨_, hk ▸ pow_mem_powIdealElts (typeNorm_mem P.host (P.R.sigW j).1 (P.R.sigW j).2 hγ) k, ?_⟩
      rw [hk, pow_mul, map_pow]
      exact congrArg (· ^ k) hz
  obtain ⟨_, H⟩ := sup_adjoin_roots P.host.φ₀ (classNumber_pos P.host.E) S hS hS'
  have hle : (⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j) ≤ imField P.host.φ₀ ⊔ IntermediateField.adjoin ℚ S := by
    refine iSup₂_le fun j hj => sup_le (sup_le le_sup_left (le_sup_of_le_right ?_)) (le_sup_of_le_right ?_)
    · exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
    · refine IntermediateField.adjoin.mono _ _ _ ?_
      rintro z ⟨i, hz⟩
      exact Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, Set.mem_iUnion.2 ⟨i, hz⟩⟩)
  have : FiniteDimensional ℚ ↥(⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j) :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  have hN : NumberField ↥(⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j) := NumberField.mk
  letI := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  refine ⟨hN, fun p hp hd => (Nat.Prime.dvd_mul hp).2 (H p hp (hd.trans ?_))⟩
  exact Int.natAbs_dvd_natAbs.2 (discr_dvd_discr _ _)
end GlobalTheory.Mem.KPsiRam
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionDegree
theorem finrank_torsionField_le : ∀ (d : ℕ) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (A : WeierstrassCurve F) [A.IsElliptic], FiniteDimensional ℚ (torsionField d A) ∧ Module.finrank ℚ (torsionField d A) ≤ Module.finrank ℚ (hilbertField d F) * Nat.card (GL (Fin 2) (ZMod 12)) := by
  intro d F _ A _
  have hint : IsIntegral ℚ (sqrtNegNat d) :=
    IsIntegral.of_pow (n := 2) (by norm_num) (by
      rw [sqrtNegNat_sq]
      exact (isIntegral_natCast d).neg)
  have : FiniteDimensional ℚ ℚ⟮sqrtNegNat d⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hH : FiniteDimensional ℚ (hilbertField d F) := by
    unfold hilbertField; infer_instance
  set H := hilbertField d F with hHdef
  let A' : WeierstrassCurve H := A.map (IntermediateField.inclusion (le_sup_right : F ≤ H)).toRingHom
  have hA : A'.baseChange ℂ = A.baseChange ℂ := by
    simp only [A', WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    rfl
  have : (A.baseChange ℂ).IsElliptic := inferInstanceAs (A.map _).IsElliptic
  have : A'.IsElliptic := by
    simp only [A']
    exact WeierstrassCurve.instIsEllipticMap _ _
  have hfin := finite_torsionCoords (A.baseChange ℂ) 12 (by norm_num)
  have halg := FieldsEx.isAlgebraic_of_torsionCoords_finite F A 12 hfin
  have : Finite (torsionCoords (A'.baseChange ℂ) 12) := hA ▸ hfin.to_subtype
  have hM : FiniteDimensional H (IntermediateField.adjoin H (torsionCoords (A'.baseChange ℂ) 12)) :=
    IntermediateField.finiteDimensional_adjoin fun z hz => (halg z (hA ▸ hz)).isIntegral.tower_top
  have hle := finrank_adjoin_le A' 12
  obtain ⟨h1, h2⟩ := finrank_sup_adjoin H (torsionCoords (A'.baseChange ℂ) 12)
  have e : torsionField d A = H ⊔ IntermediateField.adjoin ℚ (torsionCoords (A'.baseChange ℂ) 12) := by
    rw [hA]
    rfl
  rw [e]
  exact ⟨h1, h2.le.trans (Nat.mul_le_mul_left _ hle)⟩
end GlobalTheory.Mem.TorsionDegree
end
section
namespace GlobalTheory
open WeierstrassCurve WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k}
section VariableChange
omit [DecidableEq k]
end VariableChange
end GlobalTheory
end
section
namespace GlobalTheory
open WeierstrassCurve WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k}
section VariableChange
end VariableChange
end GlobalTheory
end
section
namespace GlobalTheory
open WeierstrassCurve WeierstrassCurve.Affine
variable {k : Type*} [Field k] [DecidableEq k] {W : Affine k}
section VariableChange
end VariableChange
end GlobalTheory
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
section Global
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
open Classical
theorem inertia_fixes [Algebra F H] [Algebra H M] [Algebra F M] [IsScalarTower F H M] (A : WeierstrassCurve F)
    (w : HeightOneSpectrum (𝓞 M)) (v : HeightOneSpectrum (𝓞 F)) (hv : v.asIdeal = w.asIdeal.under (𝓞 F))
    (h2 : ((2 : ℕ) : 𝓞 M) ∉ w.asIdeal) (h3 : ((3 : ℕ) : 𝓞 M) ∉ w.asIdeal) (C : VariableChange F)
    (hC : (C • A).HasGoodReduction (v.valuationSubringAtPrime F)) (σ : M ≃ₐ[H] M)
    (hσ : ∀ x : 𝓞 M, σ • x - x ∈ w.asIdeal) {x y : M} (h : (A.baseChange M).toAffine.Nonsingular x y)
    (h12 : 12 • Point.some x y h = 0) : σ x = x ∧ σ y = y := by
  set V := (w.valuation M).valuationSubring with hV
  set R := v.valuationSubringAtPrime F with hR
  have hRV : ∀ r : R, algebraMap F M r ∈ V := by
    intro r
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj v.asIdeal.primeCompl r
    have hs : algebraMap (𝓞 F) (𝓞 M) s ∉ w.asIdeal := fun e => s.2 (hv.ge (Ideal.mem_comap.2 e))
    have e1 : algebraMap F M r * ((algebraMap (𝓞 F) (𝓞 M) s : 𝓞 M) : M) = ((algebraMap (𝓞 F) (𝓞 M) a : 𝓞 M) : M) := by
      have := congrArg (fun t : R => algebraMap F M t) e
      simp only [MulMemClass.coe_mul, map_mul] at this
      exact this
    have e2 := congrArg (w.valuation M) e1
    rw [map_mul, valuation_eq_one w hs, mul_one] at e2
    rw [hV, Valuation.mem_valuationSubring_iff, e2]
    exact w.valuation_le_one _
  let φ : R →+* V := ((algebraMap F M).comp (algebraMap R F)).codRestrict V hRV
  have := hC.toIsMinimal
  let W := ((C • A).integralModel R).map φ
  have hW : (C • A).baseChange M = W.map V.subtype := by
    conv_lhs => rw [← baseChange_integralModel_eq R (C • A)]
    simp only [W, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    rfl
  have hΔ : IsUnit W.Δ := by
    have h1 := ((hasGoodReduction_iff_isElliptic_reduction R).1 hC).isUnit.ne_zero
    rw [reduction, map_Δ] at h1
    rw [map_Δ]
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 h1).map φ
  have hCC : C.map (algebraMap F M) • A.baseChange M = (C • A).baseChange M := map_variableChange A C _
  obtain ⟨_ | ⟨x', y', h'⟩, e⟩ := (variableChangePoint_bijective _ hCC).2 (Point.some x y h)
  · exact absurd e.symm (Point.some_ne_zero _)
  have t1 : 12 • Point.some x' y' h' = 0 :=
    (variableChangePoint_bijective _ hCC).1 (by rw [map_nsmul, e, h12, _root_.map_zero])
  have t2 := congrArg (Point.map (W' := (C • A).toAffine) (σ.restrictScalars F : M →ₐ[F] M)) t1
  rw [map_nsmul, Point.map_some, _root_.map_zero] at t2
  have key : σ x' = x' ∧ σ y' = y' := by
    have m2 := inv_natCast_mem w h2
    have m3 := inv_natCast_mem w h3
    rw [Nat.cast_ofNat] at m2 m3
    have hn : ∀ z ∈ V, σ z - z ∈ V.nonunits := fun z hz => by
      have h1 := valuation_sub_lt w σ hσ hz
      rw [ValuationSubring.mem_nonunits_iff_or, or_iff_not_imp_left]
      intro h0 h4
      rw [hV, Valuation.mem_valuationSubring_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 h0))] at h4
      exact absurd h1 (not_lt.2 h4)
    have aux : ∀ B : WeierstrassCurve M, B = W.map V.subtype → ∀ (h₁ : B.toAffine.Nonsingular x' y')
        (h₂ : B.toAffine.Nonsingular (σ x') (σ y')), 12 • Point.some _ _ h₁ = 0 → 12 • Point.some _ _ h₂ = 0 →
        σ x' = x' ∧ σ y' = y' := by
      rintro B rfl h₁ h₂ s₁ s₂
      obtain ⟨mx, my⟩ := torsion_mem W two_ne_zero m2 three_ne_zero m3 h₁ s₁
      exact torsion_inj W two_ne_zero m2 three_ne_zero m3 hΔ h₂ h₁ s₂ s₁ (hn _ mx) (hn _ my)
    exact aux _ hW h' _ t1 t2
  rw [variableChangePoint_some, Point.some.injEq] at e
  have hF : ∀ a : F, σ (algebraMap F M a) = algebraMap F M a := (σ.restrictScalars F).commutes
  rw [← e.1, ← e.2]
  simp [VariableChange.map, hF, key.1, key.2]
end Global
end GlobalTheory.Mem.TorsionRam
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
section Field
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
  [Algebra F H] [Algebra H M] [Algebra F M] [IsScalarTower F H M] [Algebra F ℂ] [Algebra H ℂ] [Algebra M ℂ]
  [IsScalarTower F M ℂ] [IsScalarTower H M ℂ] [IsScalarTower F H ℂ] (A : WeierstrassCurve F)
  (hsub : ∀ z ∈ torsionCoords (A.baseChange ℂ) 12, ∃ x : M, algebraMap M ℂ x = z)
  (hgen : ∀ T : Subfield M, (∀ a : H, algebraMap H M a ∈ T) →
    (∀ z : M, algebraMap M ℂ z ∈ torsionCoords (A.baseChange ℂ) 12 → z ∈ T) → ∀ z, z ∈ T)
include hsub
include hgen
theorem dvd_or_dvd (d : ℕ) (hA : HasGoodReductionOutside d A) (p : ℕ) (hp : p.Prime)
    (h : p ∣ (discr M).natAbs) : p ∣ 6 * d ∨ p ∣ (discr H).natAbs := by
  by_contra hc
  rw [not_or] at hc
  have := isGalois A hsub hgen
  obtain ⟨w, hpw, hw⟩ := exists_dvd_different hp h hc.2
  have hn : ∀ n : ℕ, n ∣ 6 * d → (n : 𝓞 M) ∉ w.asIdeal := by
    intro n hn hnw
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2
      ((Nat.Prime.coprime_iff_not_dvd hp).2 fun e => hc.1 (e.trans hn))
    have h4 := congrArg (Int.cast : ℤ → 𝓞 M) hab
    rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_one] at h4
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (h4 ▸ add_mem (Ideal.mul_mem_left _ _ hpw) (Ideal.mul_mem_left _ _ hnw)))
  have := w.isPrime
  let v : HeightOneSpectrum (𝓞 F) :=
    ⟨w.asIdeal.under (𝓞 F), inferInstance, mt Ideal.eq_bot_of_comap_eq_bot w.ne_bot⟩
  obtain ⟨C, hC⟩ := hA v fun e => hn d (Dvd.intro_left _ rfl) (by simpa using Ideal.mem_comap.1 e)
  refine GlobalTheory.DifferentBound.not_dvd_of_inertia H M w.asIdeal w.ne_bot (fun σ hσ => ?_) hw
  ext z
  refine hgen (RingHom.eqLocusField (σ : M →+* M) (RingHom.id M)) σ.commutes (fun z hz => ?_) z
  obtain ⟨x, y, h, h12, hz⟩ := exists_point A hsub hz
  have := inertia_fixes A w v rfl (hn 2 ⟨3 * d, by ring⟩) (hn 3 ⟨2 * d, by ring⟩) C hC σ hσ h h12
  rcases hz with rfl | rfl
  · exact this.1
  · exact this.2
end Field
end GlobalTheory.Mem.TorsionRam
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
theorem dvd_or_dvd_of_eq (d : ℕ) (F H M : IntermediateField ℚ ℂ) [NumberField F] [NumberField H] [NumberField M]
    (A : WeierstrassCurve F) (h1 : F ≤ H)
    (hM : M = H ⊔ IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12)) (hA : HasGoodReductionOutside d A)
    (p : ℕ) (hp : p.Prime) (h : p ∣ (discr M).natAbs) : p ∣ 6 * d ∨ p ∣ (discr H).natAbs := by
  have h2 : H ≤ M := le_sup_left.trans hM.ge
  have h3 : IntermediateField.adjoin ℚ (torsionCoords (A.baseChange ℂ) 12) ≤ M := le_sup_right.trans hM.ge
  let : Algebra F H := (IntermediateField.inclusion h1).toRingHom.toAlgebra
  let : Algebra H M := (IntermediateField.inclusion h2).toRingHom.toAlgebra
  let : Algebra F M := (IntermediateField.inclusion (h1.trans h2)).toRingHom.toAlgebra
  have : IsScalarTower F H M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F H ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F M ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower H M ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine dvd_or_dvd A (fun z hz => ⟨⟨z, h3 (IntermediateField.subset_adjoin ℚ _ hz)⟩, rfl⟩) ?_ d hA p hp h
  intro T hH hS z
  let T' : IntermediateField ℚ ℂ := (T.map (algebraMap M ℂ)).toIntermediateField fun q => by
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  have h4 : M ≤ T' := by
    refine hM.le.trans
      (sup_le (fun a ha => ⟨_, hH ⟨a, ha⟩, rfl⟩) (IntermediateField.adjoin_le_iff.2 fun a ha => ?_))
    exact ⟨⟨a, h3 (IntermediateField.subset_adjoin ℚ _ ha)⟩, hS _ ha, rfl⟩
  obtain ⟨t, ht, e⟩ := h4 z.2
  rwa [← show t = z from Subtype.ext e]
end GlobalTheory.Mem.TorsionRam
end
section
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
theorem dvd_discr_torsionField : ∀ (d : ℕ) (F : IntermediateField ℚ ℂ) [NumberField F] (A : WeierstrassCurve F)
    [A.IsElliptic] [NumberField (hilbertField d F)] [NumberField (torsionField d A)], HasGoodReductionOutside d A →
    ∀ p : ℕ, p.Prime → p ∣ (discr (torsionField d A)).natAbs →
      p ∣ 6 * d ∨ p ∣ (discr (hilbertField d F)).natAbs :=
  fun d F _ A _ _ _ hA => dvd_or_dvd_of_eq d F _ _ A le_sup_right rfl hA
end GlobalTheory.Mem.TorsionRam
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
section Sub
variable {E : Type} [Field E] [NumberField E] (φ : E →+* ℂ)
variable {φ}
end Sub
end GlobalTheory.Mem.Fld
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
theorem isRayFieldIn_hilbertField : WeberRayFieldSt → ∀ (d : ℕ) (F : IntermediateField ℚ ℂ) (A : WeierstrassCurve F),
    d.Prime → d % 4 = 3 → 3 < d → IsGoodCMCurve d F A → ∃ _ : NumberField ℚ⟮sqrtNegNat d⟯,
      discr ℚ⟮sqrtNegNat d⟯ = -(d : ℤ) ∧ Module.finrank ℚ ℚ⟮sqrtNegNat d⟯ = 2 ∧
        IsRayFieldIn (ℚ⟮sqrtNegNat d⟯.val : ℚ⟮sqrtNegNat d⟯ →+* ℂ) ⊤ (hilbertField d F) := by
  intro hW d F A hd h4 h3 hG
  set x := sqrtNegNat d with hxdef
  have hx : x ^ 2 = -(d : ℂ) := sqrtNegNat_sq d
  have hint : IsIntegral ℚ x := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (d : ℚ), Polynomial.monic_X_pow_add_C _ two_ne_zero, ?_⟩
    simp [hx]
  have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hNF : NumberField ℚ⟮x⟯ := NumberField.mk
  obtain ⟨-, hfin, habs⟩ := isGalois_finrank_discr_adjoin_sqrt_neg_prime d x hd h4 hx
  have hd0 : 0 < d := hd.pos
  have hTC : IsTotallyComplex ℚ⟮x⟯ :=
    isTotallyComplex_of_sq_eq_neg hd0 (x := IntermediateField.AdjoinSimple.gen ℚ x)
      (Subtype.ext (by simpa using hx))
  have hdisc : discr ℚ⟮x⟯ = -(d : ℤ) := by
    have hnc : NumberField.InfinitePlace.nrComplexPlaces ℚ⟮x⟯ = 1 := by
      have := IsTotallyComplex.finrank (K := ℚ⟮x⟯)
      omega
    have hs := sign_discr (K := ℚ⟮x⟯)
    rw [hnc, pow_one] at hs
    have hneg : discr ℚ⟮x⟯ < 0 := Int.sign_eq_neg_one_iff_neg.1 hs
    have h := Int.natAbs_eq (discr ℚ⟮x⟯)
    rw [habs] at h
    omega
  have hG' := hG
  obtain ⟨-, -, L, hL, -, -, -⟩ := hG
  have hlat : ∀ z, z ∈ L.lattice ↔ ∃ a : 𝓞 ℚ⟮x⟯, algebraMap ℚ⟮x⟯ ℂ (a : ℚ⟮x⟯) = z := by
    intro z
    rw [hL z]
    constructor
    · rintro ⟨hz, hzi⟩
      have hi : IsIntegral ℤ (⟨z, hz⟩ : ℚ⟮x⟯) :=
        (isIntegral_algHom_iff ((ℚ⟮x⟯).val.toRingHom.toIntAlgHom) Subtype.val_injective).1 hzi
      exact ⟨⟨⟨z, hz⟩, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(a : ℚ⟮x⟯).2,
        (RingOfIntegers.isIntegral_coe a).map ((ℚ⟮x⟯).val.toRingHom.toIntAlgHom)⟩
  have hdlt : discr ℚ⟮x⟯ < -4 := by rw [hdisc]; omega
  obtain ⟨_, hAb, hRay⟩ := hW ℚ⟮x⟯ hfin hdlt L hlat 1 one_pos
  have hone : Ideal.span {((1 : ℕ) : 𝓞 ℚ⟮x⟯)} = ⊤ := by simp
  rw [hone] at hRay
  have hRF : IsRayField ℚ⟮x⟯ (IntermediateField.adjoin ℚ⟮x⟯ (FieldSize.weberSet L 1)) ⊤ := ⟨hAb, hRay⟩
  refine ⟨hNF, hdisc, hfin, ?_⟩
  have hIn := hRF.isRayFieldIn_restrictScalars
  rw [adjoin_weberSet_one] at hIn
  have hEq : (ℚ⟮x⟯⟮(latticeCurve L).j⟯).restrictScalars ℚ = hilbertField d F := by
    rw [hilbertField_eq hG' hL]
    exact IntermediateField.adjoin_simple_adjoin_simple ℚ (latticeCurve L).j (α := x)
  rw [← hEq]
  exact hIn
end GlobalTheory.Mem.Fld
end
section
noncomputable section
open Formalism.L2.Host GlobalTheory.Published GlobalTheory.NT GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
namespace GlobalTheory.HilbertInClosure
end GlobalTheory.HilbertInClosure
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.SmallFieldPieces
section Copy
variable (ι : Qb →+* ℂ)
theorem qb_KC (d : ℕ) : qb ι (KC d) = KQ d := by
  refine qb_eq_of_map ι ?_
  rw [KQ, sqQ, IntermediateField.adjoin_map]
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_simple_le_iff.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : ι x ^ 2 = sqrtNegNat d ^ 2 := by
      rw [← map_pow, show x ^ 2 = _ from hx, sqrtNegNat_sq]
      simp
    have h2 := IntermediateField.mem_adjoin_simple_self ℚ (sqrtNegNat d)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact (show ι x ∈ KC d from h ▸ h2)
    · exact (show ι x ∈ KC d from h ▸ neg_mem h2)
  · obtain ⟨x, hx⟩ := exists_eq_of_isAlgebraic ι (z := sqrtNegNat d)
      (IsAlgebraic.of_pow two_pos (by rw [sqrtNegNat_sq]; exact (isAlgebraic_nat d).neg))
    refine IntermediateField.subset_adjoin ℚ _ ⟨x, ι.injective ?_, hx⟩
    rw [map_pow, hx, sqrtNegNat_sq]
    simp
end Copy
end GlobalTheory.SmallFieldPieces
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.SmallFieldPieces
theorem isHilbertCF_qb (hA : GlobalArtinReciprocity) (hW : WeberRayFieldSt) (ι : Qb →+* ℂ) {d : ℕ}
    {F : IntermediateField ℚ ℂ} {A : WeierstrassCurve F} (hd : d.Prime) (h4 : d % 4 = 3) (h3 : 3 < d)
    (hF : IsGoodCMCurve d F A) :
    ∃ (_ : NumberField (hilbertField d F)) (_ : FiniteDimensional ℚ (qb ι (hilbertField d F))),
      IsHilbertCF d (qb ι (hilbertField d F)) := by
  obtain ⟨hN, hdisc, h2, hR⟩ := isRayFieldIn_hilbertField hW d F A hd h4 h3 hF
  have hx : (IntermediateField.AdjoinSimple.gen ℚ (sqrtNegNat d)) ^ 2 =
      -(d : ℚ⟮sqrtNegNat d⟯) := Subtype.ext (by simpa using sqrtNegNat_sq d)
  have hTC := isTotallyComplex_of_sq_eq_neg hd.pos hx
  let j : ℚ⟮sqrtNegNat d⟯ →ₐ[ℚ] Qb :=
    ((qb ι ℚ⟮sqrtNegNat d⟯).val.toRingHom.comp (qbEquiv ι ℚ⟮sqrtNegNat d⟯).symm.toRingHom).toRatAlgHom
  have hj : ∀ x, ι (j x) = x := fun x =>
    congrArg Subtype.val ((qbEquiv ι ℚ⟮sqrtNegNat d⟯).apply_symm_apply x)
  have hr : j.fieldRange = KQ d := by
    rw [← qb_KC ι d, ← qb_imField ι j (ℚ⟮sqrtNegNat d⟯.val : ℚ⟮sqrtNegNat d⟯ →+* ℂ) hj]
    exact congrArg _ (le_antisymm (fun _ ⟨x, hx⟩ => hx ▸ x.2) fun z hz => ⟨⟨z, hz⟩, rfl⟩)
  have he : (ℚ⟮sqrtNegNat d⟯.val : ℚ⟮sqrtNegNat d⟯ →+* ℂ) = ι.comp j.toRingHom := RingHom.ext fun x => (hj x).symm
  obtain ⟨hN', h, hab, hd', hmax⟩ := hilbert_qb hA _ j ι _ (he ▸ hR)
  rw [hdisc, h2, Int.natAbs_neg, Int.natAbs_natCast] at hd' hmax
  refine ⟨hR.numberField, inferInstance, hr ▸ abelOver_of_isAbelianGalois j _ h hab, hd', fun L _ hL hU => ?_⟩
  have : NumberField L := {}
  rw [← hr] at hL
  refine hmax L hL.1 ((isAbelianGalois_iff j L hL.1).2 fun σ hσ τ hτ => hL.2.2 σ τ ?_ ?_) hU
  exacts [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ]
end GlobalTheory.SmallFieldPieces
end
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
theorem prod_orderOf_le_card_of_indep {G ι : Type} [CommGroup G] [Fintype G] [Fintype ι] (x : ι → G)
    (hx : ∀ a : ι → ℤ, ∏ i, x i ^ a i = 1 → ∀ i, x i ^ a i = 1) : ∏ i, orderOf (x i) ≤ Fintype.card G := by
  classical
  have hinj : Function.Injective (fun a : (∀ i, Fin (orderOf (x i))) => ∏ i, x i ^ (a i : ℕ)) := by
    intro a a' h
    have h1 := hx (fun i => ((a i : ℕ) : ℤ) - ((a' i : ℕ) : ℤ)) (by
      simp only [zpow_sub, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      exact mul_inv_eq_one.2 h)
    funext i
    have h2 := h1 i
    rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_eq_one] at h2
    exact Fin.ext (pow_injOn_Iio_orderOf (a i).2 (a' i).2 h2)
  simpa using Fintype.card_le_of_injective _ hinj
end GlobalTheory.Mem.Fld
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
theorem card_filter_le_log_classNumber {E : Type} [Field E] [NumberField E] (b : GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis.ClassBasis E) :
    (Finset.univ.filter fun i => b.h i ≠ 1).card ≤ Nat.log 2 (classNumber E) := by
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  have h1 : ∏ i, b.h i ≤ classNumber E := prod_orderOf_le_card_of_indep _ b.indep
  refine le_trans ?_ h1
  rw [← Finset.prod_filter_ne_one]
  refine Finset.pow_card_le_prod _ _ _ fun i hi => ?_
  have h2 := (Finset.mem_filter.1 hi).2
  have h3 := b.h_pos i
  omega
end GlobalTheory.Mem.Fld
end
section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
theorem exists_kPsiField_generators (R : Ranks) (H : Host R) (b : GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis.ClassBasis H.E) (p q : ℕ) :
    ∃ S : Finset ℂ, S.card ≤ Nat.log 2 (classNumber H.E) ∧
      (∀ y ∈ S, ∃ n : ℕ, 0 < n ∧ n ∣ classNumber H.E ∧ y ^ n ∈ imField H.φ₀) ∧
      kPsiField H b p q = imField H.φ₀ ⊔ cycField (classNumber H.E) ⊔ IntermediateField.adjoin ℚ (S : Set ℂ) := by
  classical
  choose ψ hψ using fun i : Fin b.k =>
    IsAlgClosed.exists_pow_nat_eq (H.φ₀ (typeNorm H p q (b.γ i : H.E))) (b.h_pos i)
  refine ⟨(Finset.univ.filter fun i => b.h i ≠ 1).image ψ,
    Finset.card_image_le.trans (card_filter_le_log_classNumber b), fun y hy => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨b.h i, b.h_pos i, orderOf_dvd_card, _, (hψ i).symm⟩
  · rw [kPsiField_eq H b p q ψ hψ]
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ ?_) _)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      by_cases h : b.h i = 1
      · have h1 : ψ i ∈ imField H.φ₀ := ⟨_, by have := hψ i; rw [h, pow_one] at this; exact this.symm⟩
        exact (le_sup_left.trans le_sup_left : imField H.φ₀ ≤ _) h1
      · exact (le_sup_right : IntermediateField.adjoin ℚ _ ≤ _) (IntermediateField.subset_adjoin ℚ _
          (Finset.mem_coe.2 (Finset.mem_image_of_mem ψ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))))
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨i, rfl⟩
end GlobalTheory.Mem.Fld
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
section Sub
end Sub
end GlobalTheory.Mem.Fld
end
end
section
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.Mem.Fld
section Sub
end Sub
end GlobalTheory.Mem.Fld
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.SmallFieldPieces
section Copy
variable (ι : Qb →+* ℂ)
theorem qb_cycField {n : ℕ} (hn : n ≠ 0) : qb ι (cycField n) = muFld n := by
  refine qb_eq_of_map ι ?_
  rw [muFld, IntermediateField.adjoin_map]
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (cycField_le_iff.2 ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_cycField hn (by rw [← map_pow, show x ^ n = 1 from hx, map_one])
  · have h1 : rootOne n ^ n = 1 := (Complex.isPrimitiveRoot_exp n hn).pow_eq_one
    obtain ⟨x, hx⟩ := exists_eq_of_isAlgebraic ι (z := rootOne n)
      (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (h1 ▸ isAlgebraic_one))
    exact IntermediateField.subset_adjoin ℚ _ ⟨x, ι.injective (by rw [map_pow, hx, h1, map_one]), hx⟩
end Copy
end GlobalTheory.SmallFieldPieces
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.SmallFieldPieces
theorem kPsi_qb {P : Pre} (δ : FieldDat P) (T : Frame P.host) :
    ∃ S : Fin P.R.m → Finset Qb, (∀ j, (S j).card ≤ Nat.log 2 (classNumber P.host.E)) ∧
      (∀ j, ∀ y ∈ S j, ∃ n : ℕ, 0 < n ∧ n ∣ classNumber P.host.E ∧ y ^ n ∈ T.j.fieldRange) ∧
      qb T.ι (⨆ j ∈ Set.Icc 1 P.R.m, δ.KPsi j) =
        T.j.fieldRange ⊔ muFld (classNumber P.host.E) ⊔ IntermediateField.adjoin ℚ (⋃ j, (S j : Set Qb)) := by
  choose S hc hy hK using fun j : ℕ =>
    exists_kPsiField_generators P.R P.host δ.basis (P.R.sigW j).1 (P.R.sigW j).2
  have hE := qb_imField T.ι T.j P.host.φ₀ T.phi0
  have hal : ∀ j, ∀ y ∈ S j, IsAlgebraic ℚ y := fun j y h => by
    obtain ⟨n, hn, -, x, hx⟩ := hy j y h
    exact IsAlgebraic.of_pow hn (hx ▸ (Algebra.IsAlgebraic.isAlgebraic x).algHom P.host.φ₀.toRatAlgHom)
  refine ⟨fun j => (S (j + 1)).preimage T.ι T.ι.injective.injOn, fun j => le_trans ?_ (hc (j + 1)), fun j y h => ?_, ?_⟩
  · exact Finset.card_le_card_of_injOn T.ι (fun y h => Finset.mem_preimage.1 h) T.ι.injective.injOn
  · obtain ⟨n, hn, hd, h⟩ := hy _ _ (Finset.mem_preimage.1 h)
    exact ⟨n, hn, hd, hE ▸ mem_qb.2 (by rwa [map_pow])⟩
  · have hm := P.R.two_le_m
    have : Algebra.IsAlgebraic ℚ (imField P.host.φ₀) :=
      (AlgEquiv.ofInjectiveField P.host.φ₀.toRatAlgHom).isAlgebraic
    have h0 := classNumber_ne_zero P.host.E
    have : Algebra.IsAlgebraic ℚ (cycField (classNumber P.host.E)) :=
      IntermediateField.isAlgebraic_adjoin_simple (IsIntegral.of_pow (Nat.pos_of_ne_zero h0) (by
        rw [(Complex.isPrimitiveRoot_exp _ h0).pow_eq_one]; exact isIntegral_one))
    refine qb_eq_of_map _ ?_
    rw [← hE, ← qb_cycField T.ι h0, IntermediateField.map_sup, IntermediateField.map_sup, map_qb, map_qb,
      IntermediateField.adjoin_map, Set.image_iUnion]
    have hi : ∀ j, T.ι.toRatAlgHom '' ((S j).preimage T.ι T.ι.injective.injOn : Set Qb) = S j := fun j => by
      rw [Finset.coe_preimage]
      exact Set.image_preimage_eq_of_subset fun z hz => exists_eq_of_isAlgebraic _ (hal j z hz)
    simp only [hi, FieldDat.KPsi, hK]
    refine le_antisymm (sup_le ?_ (IntermediateField.adjoin_le_iff.2 (Set.iUnion_subset fun j => ?_)))
      (iSup₂_le fun j hj => sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ ?_) _)
    · exact le_iSup₂_of_le 1 ⟨le_rfl, by omega⟩ le_sup_left
    · exact IntermediateField.adjoin_le_iff.1 (le_iSup₂_of_le (j + 1) ⟨by omega, j.2⟩ le_sup_right)
    · refine Set.subset_iUnion_of_subset ⟨j - 1, by have := hj.1; have := hj.2; omega⟩ ?_
      rw [Nat.sub_add_cancel hj.1]
end GlobalTheory.SmallFieldPieces
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.SmallFieldPieces
theorem ray_qb (hA : GlobalArtinReciprocity) {P : Pre} (δ : FieldDat P) (T : Frame P.host) :
    ∃ _ : NumberField (qb T.ι δ.ray), AbelOver T.j.fieldRange (qb T.ι δ.ray) ∧
      (discr (qb T.ι δ.ray)).natAbs ∣
        (discr P.host.E).natAbs ^ (Module.finrank ℚ (qb T.ι δ.ray) / Module.finrank ℚ P.host.E) *
          modulus P ^ Module.finrank ℚ (qb T.ι δ.ray) := by
  have he : P.host.φ₀ = T.ι.comp T.j.toRingHom := RingHom.ext fun x => (T.phi0 x).symm
  obtain ⟨hN, h, hR⟩ := isRayField_qb T.j T.ι (he ▸ δ.isRay)
  refine ⟨hN, abelOver_of_isAbelianGalois _ _ h hR.1, ?_⟩
  let := algThrough T.j _ h
  rw [finrank_div]
  refine RayDiscr.natAbs_discr_dvd hA.rayClassFieldSt _ _ _ (squarefree_modulus P) ?_ hR
  exact (((coprime_discr _ (P.g_cond 0)).mul_left (coprime_discr _ (P.g_cond 1))).mul_left
    (coprime_discr _ P.pde_cond.1)).mul_left (coprime_discr _ P.pde_cond.2)
end GlobalTheory.SmallFieldPieces
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open GlobalTheory.HilbertInClosure
open scoped nonZeroDivisors IntermediateField
namespace GlobalTheory.SmallFieldPieces
theorem exists_pieces : GlobalArtinReciprocity → WeberRayFieldSt → ∀ (X : Stages) (f : Fr X.B.toPre)
    (δ : FieldDat X.B.toPre) (T : HostTied X.toD7), ∃ P : KsPieces X.toD7 T,
      P.HK = qb T.fr.ι (hilbertField X.B.host.d δ.jField) ∧ P.rcf = qb T.fr.ι δ.ray ∧ P.M = qb T.fr.ι δ.M ∧
        P.MDel = qb T.fr.ι δ.M' ∧ P.KPs = qb T.fr.ι (⨆ j ∈ Set.Icc 1 X.B.R.m, δ.KPsi j) := by
  intro hA hW X _ δ T
  have h16 : X.B.host.d % 16 = 7 := X.B.host.hyp.2.2.2.1
  obtain ⟨hH, hH', hilb⟩ := isHilbertCF_qb hA hW T.fr.ι X.B.host.hyp.2.1 (by omega) (by omega) δ.good
  obtain ⟨hR, hab, hcond⟩ := ray_qb hA δ T.fr
  obtain ⟨hF, hEll, -, -, -, -, hred⟩ := δ.good
  obtain ⟨hMf, hdeg⟩ := TorsionDegree.finrank_torsionField_le X.B.host.d δ.jField δ.curve
  have hM : NumberField δ.M := @NumberField.of_module_finite ℚ _ _ _ _ _ hMf
  have hMq := numberField_qb T.fr.ι δ.M
  have hMM : δ.M' = δ.M := DiscRoot.discField_eq_torsionField _ _ _
  obtain ⟨hK, hKram⟩ := KPsiRam.prime_dvd_discr_iSup_kPsi _ δ
  have hKq := numberField_qb T.fr.ι (⨆ j ∈ Set.Icc 1 X.B.R.m, δ.KPsi j :)
  have hHq := numberField_qb T.fr.ι (hilbertField X.B.host.d δ.jField)
  have hram : ∀ p : ℕ, p.Prime → p ∣ (discr (qb T.fr.ι δ.M)).natAbs → p ∣ 6 * X.B.host.d := fun p hp h => by
    rw [discr_qb] at h
    have : NumberField (torsionField X.B.host.d δ.curve) := hM
    refine (TorsionRam.dvd_discr_torsionField _ _ δ.curve hred p hp h).elim id fun h => ?_
    rw [← discr_qb T.fr.ι, show (discr (qb T.fr.ι (hilbertField X.B.host.d δ.jField))).natAbs = _ from hilb.2.1] at h
    exact (hp.dvd_of_dvd_pow h).mul_left 6
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (δ.curve.Δ : ℂ) (show 0 < 12 by norm_num)
  have hzM : z ∈ δ.M := hMM ▸ ((discField_le_iff _ δ.curve).1 le_rfl).2.2.2 z hz
  have hz0 : z ≠ 0 := fun h => δ.curve.isUnit_Δ.ne_zero (Subtype.ext (by rw [← hz, h]; norm_num))
  let y := (qbEquiv T.fr.ι δ.M).symm ⟨z, hzM⟩
  have hy0 : (y : Qb) ≠ 0 := fun h => hz0 (congrArg Subtype.val
    ((map_eq_zero (qbEquiv T.fr.ι δ.M).symm).1 (Subtype.ext h)))
  obtain ⟨hy, hI, hgen⟩ := exists_twelfth_root _ y.2
  obtain ⟨S, hS1, hS2, hS3⟩ := kPsi_qb δ T.fr
  exact ⟨{
    HK := qb T.fr.ι (hilbertField X.B.host.d δ.jField)
    rcf := qb T.fr.ι δ.ray
    M := qb T.fr.ι δ.M
    MDel := qb T.fr.ι δ.M
    KPs := qb T.fr.ι (⨆ j ∈ Set.Icc 1 X.B.R.m, δ.KPsi j)
    HK_hilb := hilb
    E_le_rcf := hab.1
    rcf_abel := hab
    rcf_cond := hcond
    HK_le_M := qb_mono _ (hilbertField_le_torsionField _ _)
    M_deg := by rw [finrank_qb, finrank_qb]; exact hdeg
    M_ram := hram
    MDel_gen := ⟨y, hy, hy0, hI, hgen⟩
    MDel_ram := hram
    KPs_gen := ⟨S, hS1, hS2, hS3⟩
    KPs_ram := fun p hp h => hKram p hp (by rwa [discr_qb] at h)
    M_le_MDel := le_rfl
    E_le_KPs := hS3 ▸ le_sup_left.trans le_sup_left }, rfl, rfl, rfl, by rw [hMM], rfl⟩
end GlobalTheory.SmallFieldPieces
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Host Formalism.L2.Rows GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem solution : GlobalArtinReciprocity → WeberRayFieldSt → ∀ (X : Stages) (f : Fr X.B.toPre) (δ : FieldDat X.B.toPre) (T : HostTied X.toD7), ∃ P : KsPieces X.toD7 T, P.HK = qb T.fr.ι (hilbertField X.B.host.d δ.jField) ∧ P.rcf = qb T.fr.ι δ.ray ∧ P.M = qb T.fr.ι δ.M ∧ P.MDel = qb T.fr.ι δ.M' ∧ P.KPs = qb T.fr.ι (⨆ j ∈ Set.Icc 1 X.B.R.m, δ.KPsi j) := by
  first | exact @GlobalTheory.SmallFieldPieces.exists_pieces | exact GlobalTheory.SmallFieldPieces.exists_pieces | (intros; apply GlobalTheory.SmallFieldPieces.exists_pieces <;> assumption)
