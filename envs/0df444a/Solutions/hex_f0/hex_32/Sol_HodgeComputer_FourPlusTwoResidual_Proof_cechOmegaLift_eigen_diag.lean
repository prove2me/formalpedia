-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_eigen_diag
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:36:24.436403+00:00
-- url     : https://prove2.me/submissions/d294a43b-de5a-4440-aec5-984ca1df480d

import Definitions.hex_9c.hex_52.Def_HodgeComputerFPT_CechOmegaLift_Eigen

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section EigenDiagProof

open FptNormContactMap

section SmoothThreefoldProof

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

section EigenSec

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

theorem irrelevant_le_map_of_bij {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ : Function.Bijective φ) :
    letI := CyclicGradRing.gradedRing hH
    HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
      (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ := by
  classical
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  intro y hy
  obtain ⟨x, rfl⟩ := hφ.2 y
  refine Ideal.mem_map_of_mem φ.toRingHom ?_
  have hy' : GradedRing.proj 𝒜 0 (φ x) = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 (φ x)).mp hy
  change x ∈ HomogeneousIdeal.irrelevant 𝒜
  rw [HomogeneousIdeal.mem_irrelevant_iff]
  have hdec : DirectSum.decompose 𝒜 (φ x) 0 =
      ⟨φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H),
        φ.map_mem (DirectSum.decompose 𝒜 x 0).2⟩ := by
    have hsum : φ x = ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
        φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      exact map_sum φ _ _
    have hds_sum : ∀ (s : Finset ℕ) (g : ℕ → DirectSum ℕ fun i => 𝒜 i),
        (∑ d ∈ s, g d) 0 = ∑ d ∈ s, g d 0 := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]
    have hp0 : DirectSum.decompose 𝒜 (φ x) 0 =
        ∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H)) 0 := by
      have h1 := congrArg (DirectSum.decomposeAddEquiv 𝒜) hsum
      rw [map_sum] at h1
      have h2 := congrFun (congrArg DFunLike.coe h1) 0
      rw [DirectSum.decomposeAddEquiv_apply] at h2
      rw [h2, hds_sum]; rfl
    rw [hp0]
    by_cases h0 : 0 ∈ (DirectSum.decompose 𝒜 x).support
    · rw [Finset.sum_eq_single 0]
      · exact Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x 0).2))
      · intro d _ hd0
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      · intro hnot; exact (hnot h0).elim
    · have hx0 : (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) = 0 := by
        have h0' : DirectSum.decompose 𝒜 x 0 = 0 :=
          (DFinsupp.notMem_support_iff (f := DirectSum.decompose 𝒜 x) (i := 0)).mp h0
        exact congrArg Subtype.val h0'
      apply Subtype.ext
      change (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H)) 0 : 𝒜 0).1 =
        φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H)
      rw [hx0, map_zero]
      have hsum0 : (∑ d ∈ (DirectSum.decompose 𝒜 x).support,
          DirectSum.decompose 𝒜 (φ (DirectSum.decompose 𝒜 x d : CyclicGradRing K H)) 0 : 𝒜 0) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have hd0 : d ≠ 0 := fun h => h0 (h ▸ hd)
        exact Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 (φ.map_mem (DirectSum.decompose 𝒜 x d).2) hd0)
      rw [hsum0]; rfl
  have h0eq : φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) = 0 := by
    have hval : (DirectSum.decompose 𝒜 (φ x) 0 : CyclicGradRing K H) =
        φ (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) := congrArg Subtype.val hdec
    rw [← hval]; simpa [GradedRing.proj_apply] using hy'
  have hx0 : (DirectSum.decompose 𝒜 x 0 : CyclicGradRing K H) = 0 :=
    hφ.1 (h0eq.trans (map_zero φ).symm)
  simpa [GradedRing.proj_apply] using hx0

theorem projMap_comp_sTH {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (MvPolynomial.C c)) :
    projMapTH hH φ hφ_irr ≫ sTH hH = sTH hH := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  change Proj.map φ hφ_irr ≫ sTH hH = sTH hH
  refine (Proj.mapAffineOpenCover φ hφ_irr).openCover.hom_ext _ _ fun s => ?_
  let n : ℕ := s.1.1
  have hn : 0 < n := s.1.2
  let x : CyclicGradRing K H := s.2.1
  have hx : x ∈ CyclicGradRing.grade K H n := s.2.2
  change Proj.awayι (CyclicGradRing.grade K H) (φ x) (φ.map_mem hx) hn ≫ Proj.map φ hφ_irr ≫ sTH hH =
    Proj.awayι (CyclicGradRing.grade K H) (φ x) (φ.map_mem hx) hn ≫ sTH hH
  rw [Proj.awayι_comp_map_assoc φ hφ_irr hn x hx,
    sTH, Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine congrArg (fun g => Spec.map g) ?_
  apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  apply HomogeneousLocalization.val_injective
  have h1 : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)) (gradZeroEquiv hH c) =
      HomogeneousLocalization.mk { deg := 0, num := gradZeroEquiv hH c, den := 1, den_mem := one_mem _ } := rfl
  have h2 : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (φ x))) (gradZeroEquiv hH c) =
      HomogeneousLocalization.mk { deg := 0, num := gradZeroEquiv hH c, den := 1, den_mem := one_mem _ } := rfl
  change (HomogeneousLocalization.Away.map φ x
      ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers x)) (gradZeroEquiv hH c))).val =
    ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (φ x))) (gradZeroEquiv hH c)).val
  rw [h1, h2, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  simp only [gradZeroEquiv, RingEquiv.coe_mk, Equiv.coe_fn_mk, hφ_K c]
  congr 1
  exact Subtype.ext (by change φ 1 = 1; exact map_one φ)

private lemma basicOpen_smul_eq (s : CyclicGradRing K H) (c : K) (hc : IsUnit c) :
    letI := CyclicGradRing.gradedRing hH
    Proj.basicOpen (CyclicGradRing.grade K H) (c • s) =
      Proj.basicOpen (CyclicGradRing.grade K H) s := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  ext x
  simp only [Proj.mem_basicOpen, SetLike.mem_coe]
  constructor
  · intro hcs hs
    exact hcs (by rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ hs)
  · intro hs hcs
    apply hs
    have hsm := Ideal.mul_mem_left x.asHomogeneousIdeal.toIdeal
      (algebraMap K (CyclicGradRing K H) hc.unit⁻¹.1) hcs
    rwa [← Algebra.smul_def, smul_smul, hc.val_inv_mul, one_smul] at hsm

/-- Pullback of `secOf k hV g hg` under a diagonal graded endomorphism `φ` scaling `Z_k ↦ c_k • Z_k`
and `g ↦ λ_g • g`. -/
private lemma secPullback_secOf_diag {φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H}
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ c : K, φ (CyclicGradRing.ofBase (MvPolynomial.C c)) =
      CyclicGradRing.ofBase (MvPolynomial.C c))
    (k : Fin 4) (ck ckinv : K) (hck : ck * ckinv = 1) (hZk : φ (Z_hom H k.castSucc) = ck • Z_hom H k.castSucc)
    {d : ℕ} (g : CyclicGradRing K H) (hg : g ∈ CyclicGradRing.grade K H d)
    (lg : K) (hφg : φ g = lg • g)
    {U V : (THScheme hH).Opens}
    (hUV : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ V)
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hVk : letI := CyclicGradRing.gradedRing hH
      V ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUV (secOf hH k hVk g hg) =
      (lg * ckinv ^ d) • secOf hH k hUk g hg := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let 𝒜 := CyclicGradRing.grade K H
  let f := Proj.map φ hφ_irr
  have hZk_mem : Z_hom H k.castSucc ∈ 𝒜 1 := Z_hom_mem_one H k
  have hU_pre : U ≤ Proj.basicOpen 𝒜 (φ (Z_hom H k.castSucc)) := by
    rw [hZk, basicOpen_smul_eq hH _ ck (isUnit_iff_exists_inv.mpr ⟨ckinv, hck⟩)]; exact hUk
  have hLHS : secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUV (secOf hH k hVk g hg) =
      ((THScheme hH).presheaf.map (homOfLE hU_pre).op).hom
        ((Proj.awayToSection 𝒜 (φ (Z_hom H k.castSucc))).hom
          (HomogeneousLocalization.Away.map φ (Z_hom H k.castSucc)
            (HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)))) := by
    have hUV' : U ≤ f ⁻¹ᵁ V := hUV
    change (Proj.awayToSection 𝒜 (Z_hom H k.castSucc) ≫
      (THScheme hH).presheaf.map (homOfLE hVk).op ≫ f.appLE V U hUV').hom _ = _
    rw [Scheme.Hom.map_appLE]
    have hUle : U ≤ f ⁻¹ᵁ Proj.basicOpen 𝒜 (Z_hom H k.castSucc) := fun x hx => hVk (hUV hx)
    have hcomp : f.appLE (Proj.basicOpen 𝒜 (Z_hom H k.castSucc)) U hUle =
        f.appLE (Proj.basicOpen 𝒜 (Z_hom H k.castSucc)) (Proj.basicOpen 𝒜 (φ (Z_hom H k.castSucc))) le_rfl ≫
          (THScheme hH).presheaf.map (homOfLE hU_pre).op :=
      (Scheme.Hom.appLE_map _ _ _).symm
    rw [hcomp, ← Category.assoc, Proj.awayToSection_comp_appLE φ hφ_irr hZk_mem, Category.assoc]
    rfl
  rw [hLHS, HomogeneousLocalization.Away.map_mk]
  have hscalar : (lg * ckinv ^ d) • secOf hH k hUk g hg =
      awayToSec hH hUk (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (gradZeroEquiv hH (lg * ckinv ^ d)) *
        HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)) := by
    rw [Algebra.smul_def, ← awayToSec_fromZero hH hZk_mem Nat.zero_lt_one hUk, map_mul]
    rfl
  rw [hscalar]
  unfold awayToSec
  apply Subtype.ext
  funext ⟨p, hp⟩
  have : p.asHomogeneousIdeal.toIdeal.IsPrime := p.isPrime
  apply HomogeneousLocalization.val_injective
  have h1 : (((((THScheme hH).presheaf.map (homOfLE hU_pre).op).hom
        ((Proj.awayToSection 𝒜 (φ (Z_hom H k.castSucc))).hom
          (HomogeneousLocalization.Away.mk 𝒜 (φ.map_mem hZk_mem) d (φ g)
            (φ.map_mem (by rw [smul_eq_mul, mul_one]; exact hg))))).val)
        ⟨p, hp⟩).val =
      IsLocalization.map (M := Submonoid.powers (φ (Z_hom H k.castSucc))) (T := p.1.toIdeal.primeCompl) _
        (RingHom.id _) (Submonoid.powers_le.mpr (hU_pre hp))
        (HomogeneousLocalization.Away.mk 𝒜 (φ.map_mem hZk_mem) d (φ g)
          (φ.map_mem (by rw [smul_eq_mul, mul_one]; exact hg))).val :=
    ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (φ (Z_hom H k.castSucc)) _ ⟨p, hU_pre hp⟩
  have h2 : (((((THScheme hH).presheaf.map (homOfLE hUk).op).hom
        ((Proj.awayToSection 𝒜 (Z_hom H k.castSucc)).hom
          (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
              (gradZeroEquiv hH (lg * ckinv ^ d)) *
            HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)))).val)
        ⟨p, hp⟩).val =
      IsLocalization.map (M := Submonoid.powers (Z_hom H k.castSucc)) (T := p.1.toIdeal.primeCompl) _
        (RingHom.id _) (Submonoid.powers_le.mpr (hUk hp))
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
            (gradZeroEquiv hH (lg * ckinv ^ d)) *
          HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)).val :=
    ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 (Z_hom H k.castSucc) _ ⟨p, hUk hp⟩
  have hmid :
      IsLocalization.map (M := Submonoid.powers (φ (Z_hom H k.castSucc))) (T := p.1.toIdeal.primeCompl)
        (Localization p.1.toIdeal.primeCompl) (RingHom.id _) (Submonoid.powers_le.mpr (hU_pre hp))
        (HomogeneousLocalization.Away.mk 𝒜 (φ.map_mem hZk_mem) d (φ g)
          (φ.map_mem (by rw [smul_eq_mul, mul_one]; exact hg))).val =
      IsLocalization.map (M := Submonoid.powers (Z_hom H k.castSucc)) (T := p.1.toIdeal.primeCompl)
        (Localization p.1.toIdeal.primeCompl) (RingHom.id _) (Submonoid.powers_le.mpr (hUk hp))
        (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
            (gradZeroEquiv hH (lg * ckinv ^ d)) *
          HomogeneousLocalization.Away.mk 𝒜 hZk_mem d g (by rw [smul_eq_mul, mul_one]; exact hg)).val := by
    have hfz : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (Z_hom H k.castSucc))
        (gradZeroEquiv hH (lg * ckinv ^ d))).val =
        Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C (lg * ckinv ^ d))) 1 := rfl
    rw [HomogeneousLocalization.val_mul, hfz]
    let d1 : Submonoid.powers (φ (Z_hom H k.castSucc)) := ⟨(φ (Z_hom H k.castSucc)) ^ d, d, rfl⟩
    let d2 : Submonoid.powers (Z_hom H k.castSucc) := ⟨(Z_hom H k.castSucc) ^ d, d, rfl⟩
    change IsLocalization.map (Localization p.1.toIdeal.primeCompl) (RingHom.id _) _ (Localization.mk (φ g) d1) =
      IsLocalization.map (Localization p.1.toIdeal.primeCompl) (RingHom.id _) _
        (Localization.mk (CyclicGradRing.ofBase (MvPolynomial.C (lg * ckinv ^ d))) (1 : Submonoid.powers (Z_hom H k.castSucc)) *
          Localization.mk g d2)
    rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk', Localization.mk_eq_mk',
      IsLocalization.map_mk', IsLocalization.map_mk',
      ← Localization.mk_eq_mk']
    refine Localization.mk_eq_mk_iff.mpr (Localization.r_iff_exists.mpr
      ⟨(1 : p.1.toIdeal.primeCompl), ?_⟩)
    simp only [OneMemClass.coe_one, one_mul, d1, d2, RingHom.id_apply, hφg, hZk, smul_pow]
    have halg : CyclicGradRing.ofBase (H := H) (MvPolynomial.C (lg * ckinv ^ d)) * g =
        (lg * ckinv ^ d) • g := by
      rw [Algebra.smul_def]; rfl
    have hpow1 : ckinv ^ d * ck ^ d = 1 := by rw [← mul_pow, mul_comm ckinv ck, hck, one_pow]
    rw [halg, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.mul_smul_comm, smul_smul,
      show ck ^ d * (lg * ckinv ^ d) = lg * (ckinv ^ d * ck ^ d) by ring, hpow1, mul_one]
  exact (h1.trans hmid).trans h2.symm

private lemma GInvSec_pullback_diag
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUU : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ U) :
    secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUU (GInvSec hH i k hU) =
      (c i * c k.castSucc ^ (6 - wt5 i)) • GInvSec hH i k hU := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hf_sTH := projMap_comp_sTH hH hφ_irr hφ_K
  have hUZ := hU.trans (basicOpen_gk_le_Z hH i k)
  have hG_pull : secPullback hf_sTH hUU (GSec hH k hUZ i) =
      (cinv i * cinv k.castSucc ^ (6 - wt5 i)) • GSec hH k hUZ i :=
    secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (G_hom H i) (G_hom_mem hH i) (cinv i) (hG i) hUU hUZ hUZ
  have hmul1 := congrArg (secPullback hf_sTH hUU) (GSec_mul_GInvSec hH i k hU)
  rw [map_mul, map_one, hG_pull] at hmul1
  have hinv_s : (cinv i * cinv k.castSucc ^ (6 - wt5 i)) * (c i * c k.castSucc ^ (6 - wt5 i)) = 1 := by
    calc (cinv i * cinv k.castSucc ^ (6 - wt5 i)) * (c i * c k.castSucc ^ (6 - wt5 i))
        = (c i * cinv i) * (c k.castSucc * cinv k.castSucc) ^ (6 - wt5 i) := by rw [mul_pow]; ring
      _ = 1 := by rw [hc i, hc k.castSucc, one_pow, mul_one]
  calc
    secPullback hf_sTH hUU (GInvSec hH i k hU)
      = (GInvSec hH i k hU * GSec hH k hUZ i) * secPullback hf_sTH hUU (GInvSec hH i k hU) := by
          rw [GInvSec_mul_GSec hH i k hU, one_mul]
    _ = (c i * c k.castSucc ^ (6 - wt5 i)) •
          (GInvSec hH i k hU * ((cinv i * cinv k.castSucc ^ (6 - wt5 i)) • GSec hH k hUZ i *
            secPullback hf_sTH hUU (GInvSec hH i k hU))) := by
          rw [smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (c i * _), hinv_s, one_smul, mul_assoc]
    _ = (c i * c k.castSucc ^ (6 - wt5 i)) • GInvSec hH i k hU := by
          rw [hmul1, mul_one]

private lemma diagAut_omega_alg {A : Type} [CommRing A] [Algebra K A]
    (ψ : A →ₐ[K] A) (z : Fin 5 → A) (d dinv : Fin 5 → K) (hd : ∀ s, d s * dinv s = 1)
    (hz : ∀ s, ψ (z s) = d s • z s) (i j : Fin 5)
    (R Gi Gj : A) (lR lGi lGj lam : K)
    (hR : ψ R = lR • R) (hGi : ψ Gi = lGi • Gi) (hGj : ψ Gj = lGj • Gj)
    (hlam : lR * lGi * lGj * ((dinv i * dinv j) * ∏ s : Fin 5, d s) = lam) :
    deRhamMap ψ 2 ((-(R * Gi * Gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
      lam • ((-(R * Gi * Gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) := by
  rw [deRhamMap_smul, deRhamMap_ThetaForm]
  have hz' : ψ ∘ z = fun s => algebraMap K A (d s) * z s := funext fun s => by
    change ψ (z s) = _; rw [hz s, Algebra.smul_def]
  have hDz' : (kaehlerMap ψ) ∘ (fun s => KaehlerDifferential.D K A (z s)) =
      fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s) := funext fun s => by
    change kaehlerMap ψ (KaehlerDifferential.D K A (z s)) = _
    rw [kaehlerMap_D, hz s, Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  rw [hz', hDz']
  have hTh_diag := ThetaForm_diag_scale z (fun s => KaehlerDifferential.D K A (z s)) (fun s => algebraMap K A (d s)) i j
  have hTh : ThetaForm (fun s => algebraMap K A (d s) * z s)
      (fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s)) i j =
      ((dinv i * dinv j) * ∏ s : Fin 5, d s) •
        ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j := by
    have h1' := congrArg (fun x => (algebraMap K A (dinv i * dinv j)) • x) hTh_diag
    have hinv : (dinv i * dinv j) * (d i * d j) = 1 := by
      calc (dinv i * dinv j) * (d i * d j) = (d i * dinv i) * (d j * dinv j) := by ring
        _ = 1 := by rw [hd i, hd j, mul_one]
    simp only [smul_smul, ← map_mul, hinv, map_one, one_smul, ← map_prod] at h1'
    simpa only [← map_mul, algebraMap_smul A] using h1'
  rw [hTh, map_neg, map_mul, map_mul, hR, hGi, hGj, smul_mul_smul_comm, smul_mul_smul_comm,
    ← smul_neg, smul_comm, smul_assoc, smul_smul, mul_comm ((dinv i * dinv j) * _), hlam]

private lemma diagAut_tau_alg {A : Type} [CommRing A] [Algebra K A]
    (ψ : A →ₐ[K] A) (z : Fin 5 → A) (d dinv : Fin 5 → K) (hd : ∀ s, d s * dinv s = 1)
    (hz : ∀ s, ψ (z s) = d s • z s) (i : Fin 5)
    (R dR dG Gi : A) (lR ldR ldG lGi lam : K)
    (hR : ψ R = lR • R) (hdR : ψ dR = ldR • dR) (hdG : ψ dG = ldG • dG) (hGi : ψ Gi = lGi • Gi)
    (hs1 : ldR * lGi ^ 2 * (dinv i * ∏ s : Fin 5, d s) = lam)
    (hs2 : lR * ldG * lGi ^ 3 * (dinv i * ∏ s : Fin 5, d s) = lam) :
    deRhamMap ψ 3 ((-(dR * Gi ^ 2 - R * dG * Gi ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i) =
      lam • ((-(dR * Gi ^ 2 - R * dG * Gi ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i) := by
  rw [deRhamMap_smul, deRhamMap_PhiForm]
  have hz' : ψ ∘ z = fun s => algebraMap K A (d s) * z s := funext fun s => by
    change ψ (z s) = _; rw [hz s, Algebra.smul_def]
  have hDz' : (kaehlerMap ψ) ∘ (fun s => KaehlerDifferential.D K A (z s)) =
      fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s) := funext fun s => by
    change kaehlerMap ψ (KaehlerDifferential.D K A (z s)) = _
    rw [kaehlerMap_D, hz s, Algebra.smul_def, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  rw [hz', hDz']
  have hPh_diag := PhiForm_diag_scale z (fun s => KaehlerDifferential.D K A (z s)) (fun s => algebraMap K A (d s)) i
  have hPh : PhiForm (fun s => algebraMap K A (d s) * z s)
      (fun s => algebraMap K A (d s) • KaehlerDifferential.D K A (z s)) i =
      (dinv i * ∏ s : Fin 5, d s) •
        PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i := by
    have h1' := congrArg (fun x => (algebraMap K A (dinv i)) • x) hPh_diag
    have hinv : dinv i * d i = 1 := by rw [mul_comm, hd i]
    simp only [smul_smul, ← map_mul, hinv, map_one, one_smul, ← map_prod] at h1'
    simpa only [← map_mul, algebraMap_smul A] using h1'
  rw [hPh, map_neg, map_sub, map_mul, map_mul, map_mul, map_pow, map_pow,
    hR, hdR, hdG, hGi, smul_pow, smul_pow, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_comm, ← smul_assoc, smul_neg, smul_sub, smul_smul, smul_smul,
    mul_comm (dinv i * _), hs1, mul_comm (dinv i * _), hs2, ← smul_sub, ← smul_neg, smul_assoc]

private lemma diagAut_pullback_omegaSec
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUU : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ U) :
    deRhamMap (secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUU) 2 (omegaSec hH hP4 i j k hUi hUj) =
      (μ * ∏ s : Fin 5, c s) • omegaSec hH hP4 i j k hUi hUj := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hf_sTH := projMap_comp_sTH hH hφ_irr hφ_K
  have hUZ := hUi.trans (basicOpen_gk_le_Z hH i k)
  let d : Fin 5 → K := fun s => c s * cinv k.castSucc ^ wt5 s
  let dinv : Fin 5 → K := fun s => cinv s * c k.castSucc ^ wt5 s
  have hd : ∀ s, d s * dinv s = 1 := fun s => by
    calc (c s * cinv k.castSucc ^ wt5 s) * (cinv s * c k.castSucc ^ wt5 s)
        = (c s * cinv s) * (c k.castSucc * cinv k.castSucc) ^ wt5 s := by rw [mul_pow]; ring
      _ = 1 := by rw [hc s, hc k.castSucc, one_pow, mul_one]
  have hprod_d : ∏ s : Fin 5, d s = (∏ s : Fin 5, c s) * cinv k.castSucc ^ 6 := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_wt5]
  have hscalar_eq : (μ * cinv k.castSucc ^ 6) * (c i * c k.castSucc ^ (6 - wt5 i)) *
      (c j * c k.castSucc ^ (6 - wt5 j)) * ((dinv i * dinv j) * ∏ s : Fin 5, d s) =
      μ * ∏ s : Fin 5, c s := by
    rw [hprod_d]; dsimp only [dinv]
    have hwi := wt5_le_two i; have hwj := wt5_le_two j
    have hck12 : c k.castSucc ^ (6 - wt5 i) * c k.castSucc ^ (6 - wt5 j) *
        c k.castSucc ^ wt5 i * c k.castSucc ^ wt5 j * (cinv k.castSucc ^ 6 * cinv k.castSucc ^ 6) = 1 := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
        show 6 - wt5 i + (6 - wt5 j) + wt5 i + wt5 j = 12 by omega,
        show (6 : ℕ) + 6 = 12 by decide, ← mul_pow, hc k.castSucc, one_pow]
    calc (μ * cinv k.castSucc ^ 6) * (c i * c k.castSucc ^ (6 - wt5 i)) *
          (c j * c k.castSucc ^ (6 - wt5 j)) *
          ((cinv i * c k.castSucc ^ wt5 i * (cinv j * c k.castSucc ^ wt5 j)) *
            ((∏ s : Fin 5, c s) * cinv k.castSucc ^ 6))
        = (μ * ∏ s : Fin 5, c s) * (c i * cinv i) * (c j * cinv j) *
          (c k.castSucc ^ (6 - wt5 i) * c k.castSucc ^ (6 - wt5 j) *
           c k.castSucc ^ wt5 i * c k.castSucc ^ wt5 j * (cinv k.castSucc ^ 6 * cinv k.castSucc ^ 6)) := by ring
      _ = μ * ∏ s : Fin 5, c s := by rw [hc i, hc j, hck12, mul_one, mul_one, mul_one]
  exact diagAut_omega_alg (secPullback hf_sTH hUU) (zSec hH k hUZ) d dinv hd
    (fun s => secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (Z_hom H s) (Z_hom_mem H s) (c s) (hZ s) hUU hUZ hUZ)
    i j (RSec hH hP4 k hUZ) (GInvSec hH i k hUi) (GInvSec hH j k hUj)
    (μ * cinv k.castSucc ^ 6) (c i * c k.castSucc ^ (6 - wt5 i)) (c j * c k.castSucc ^ (6 - wt5 j))
    (μ * ∏ s : Fin 5, c s)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (R_hom H P4) (R_hom_mem H hP4) μ hR hUU hUZ hUZ)
    (GInvSec_pullback_diag hH φ hφ_irr hφ_K c cinv hc hZ hG i k hUi hUU)
    (GInvSec_pullback_diag hH φ hφ_irr hφ_K c cinv hc hZ hG j k hUj hUU)
    hscalar_eq

private lemma diagAut_pullback_tauSec
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (hdR : ∀ s, φ (R_deriv H P4 s) = (μ * cinv s) • R_deriv H P4 s)
    (hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i)
    (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUU : U ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ U) :
    deRhamMap (secPullback (projMap_comp_sTH hH hφ_irr hφ_K) hUU) 3 (tauSec hH hP4 i k hUi) =
      (μ * ∏ s : Fin 5, c s) • tauSec hH hP4 i k hUi := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hf_sTH := projMap_comp_sTH hH hφ_irr hφ_K
  have hUZ := hUi.trans (basicOpen_gk_le_Z hH i k)
  let d : Fin 5 → K := fun s => c s * cinv k.castSucc ^ wt5 s
  let dinv : Fin 5 → K := fun s => cinv s * c k.castSucc ^ wt5 s
  have hd : ∀ s, d s * dinv s = 1 := fun s => by
    calc (c s * cinv k.castSucc ^ wt5 s) * (cinv s * c k.castSucc ^ wt5 s)
        = (c s * cinv s) * (c k.castSucc * cinv k.castSucc) ^ wt5 s := by rw [mul_pow]; ring
      _ = 1 := by rw [hc s, hc k.castSucc, one_pow, mul_one]
  have hprod_d : ∏ s : Fin 5, d s = (∏ s : Fin 5, c s) * cinv k.castSucc ^ 6 := by
    simp only [d, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_wt5]
  have hwi := wt5_le_two i
  have hs1 : (μ * cinv i * cinv k.castSucc ^ (6 - wt5 i)) *
      (c i * c k.castSucc ^ (6 - wt5 i)) ^ 2 * (dinv i * ∏ s : Fin 5, d s) =
      μ * ∏ s : Fin 5, c s := by
    rw [hprod_d]; dsimp only [dinv]
    have hck : (c k.castSucc ^ (6 - wt5 i)) ^ 2 * c k.castSucc ^ wt5 i *
        (cinv k.castSucc ^ (6 - wt5 i) * cinv k.castSucc ^ 6) = 1 := by
      rw [← pow_mul, ← pow_add, ← pow_add,
        show (6 - wt5 i) * 2 + wt5 i = 6 - wt5 i + 6 by omega, ← mul_pow, hc k.castSucc, one_pow]
    calc (μ * cinv i * cinv k.castSucc ^ (6 - wt5 i)) *
          (c i * c k.castSucc ^ (6 - wt5 i)) ^ 2 *
          ((cinv i * c k.castSucc ^ wt5 i) * ((∏ s : Fin 5, c s) * cinv k.castSucc ^ 6))
        = (μ * ∏ s : Fin 5, c s) * (c i * cinv i) ^ 2 *
          ((c k.castSucc ^ (6 - wt5 i)) ^ 2 * c k.castSucc ^ wt5 i *
           (cinv k.castSucc ^ (6 - wt5 i) * cinv k.castSucc ^ 6)) := by ring
      _ = μ * ∏ s : Fin 5, c s := by rw [hc i, one_pow, hck, mul_one, mul_one]
  have hs2 : (μ * cinv k.castSucc ^ 6) * (cinv i * cinv i * cinv k.castSucc ^ (6 - wt5 i - wt5 i)) *
      (c i * c k.castSucc ^ (6 - wt5 i)) ^ 3 * (dinv i * ∏ s : Fin 5, d s) =
      μ * ∏ s : Fin 5, c s := by
    rw [hprod_d]; dsimp only [dinv]
    have hck : (c k.castSucc ^ (6 - wt5 i)) ^ 3 * c k.castSucc ^ wt5 i *
        (cinv k.castSucc ^ 6 * cinv k.castSucc ^ (6 - wt5 i - wt5 i) * cinv k.castSucc ^ 6) = 1 := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add,
        show (6 - wt5 i) * 3 + wt5 i = 6 + (6 - wt5 i - wt5 i) + 6 by omega,
        ← mul_pow, hc k.castSucc, one_pow]
    calc (μ * cinv k.castSucc ^ 6) * (cinv i * cinv i * cinv k.castSucc ^ (6 - wt5 i - wt5 i)) *
          (c i * c k.castSucc ^ (6 - wt5 i)) ^ 3 *
          ((cinv i * c k.castSucc ^ wt5 i) * ((∏ s : Fin 5, c s) * cinv k.castSucc ^ 6))
        = (μ * ∏ s : Fin 5, c s) * (c i * cinv i) ^ 3 *
          ((c k.castSucc ^ (6 - wt5 i)) ^ 3 * c k.castSucc ^ wt5 i *
           (cinv k.castSucc ^ 6 * cinv k.castSucc ^ (6 - wt5 i - wt5 i) * cinv k.castSucc ^ 6)) := by ring
      _ = μ * ∏ s : Fin 5, c s := by rw [hc i, one_pow, hck, mul_one, mul_one]
  exact diagAut_tau_alg (secPullback hf_sTH hUU) (zSec hH k hUZ) d dinv hd
    (fun s => secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (Z_hom H s) (Z_hom_mem H s) (c s) (hZ s) hUU hUZ hUZ)
    i (RSec hH hP4 k hUZ) (dRSec hH hP4 k hUZ i) (dGSec hH k hUZ i i) (GInvSec hH i k hUi)
    (μ * cinv k.castSucc ^ 6) (μ * cinv i * cinv k.castSucc ^ (6 - wt5 i))
    (cinv i * cinv i * cinv k.castSucc ^ (6 - wt5 i - wt5 i))
    (c i * c k.castSucc ^ (6 - wt5 i)) (μ * ∏ s : Fin 5, c s)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (R_hom H P4) (R_hom_mem H hP4) μ hR hUU hUZ hUZ)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (R_deriv H P4 i) (R_deriv_mem H hP4 i) (μ * cinv i) (hdR i) hUU hUZ hUZ)
    (secPullback_secOf_diag hH hφ_irr hφ_K k (c k.castSucc) (cinv k.castSucc) (hc _) (hZ _)
      (G_deriv H i i) (G_deriv_mem hH i i) (cinv i * cinv i) (hdG i) hUU hUZ hUZ)
    (GInvSec_pullback_diag hH φ hφ_irr hφ_K c cinv hc hZ hG i k hUi hUU)
    hs1 hs2

private lemma mapH_mkH_eq_smul {C : KComplex.{0, 0} K} (f : KChainMap C C) (n : ℤ)
    (x : C.obj n) (hx : C.d n x = 0) (r : K) (hfx : f.f n x = r • x) :
    f.mapH n (C.mkH n x hx) = r • C.mkH n x hx := by
  rw [KChainMap.mapH_mkH]
  have hsub : (⟨f.f n x, by rw [KComplex.cycles, LinearMap.mem_ker, f.comm_apply, hx, map_zero]⟩ :
      C.cycles n) = r • ⟨x, hx⟩ := Subtype.ext hfx
  change (C.boundariesInCycles n).mkQ ⟨f.f n x, _⟩ = r • (C.boundariesInCycles n).mkQ ⟨x, hx⟩
  rw [hsub, map_smul]

private lemma pullbackChainMap_f_apply {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (covX : FinAffineCover X) (covY : FinAffineCover Y)
    (ρ : Fin covX.m → Fin covY.m)
    (hf_cov : ∀ i : Fin covX.m, covX.open_ i ≤ f ⁻¹ᵁ covY.open_ (ρ i))
    (n p q : ℕ) (h : PLift (p + q = n))
    (x : (cechDeRhamBicomplex sY covY).totObj n) (α : Fin (q + 1) → Fin covX.m)
    (hinter : covX.inter α ≤ f ⁻¹ᵁ covY.inter (ρ ∘ α)) :
    let x' : (cechDeRhamComplex sY covY).obj (Int.ofNat n) := x
    ((pullbackChainMap hf covX covY ρ hf_cov).f (Int.ofNat n) x' : (cechDeRhamBicomplex sX covX).totObj n) p q h α =
      deRhamMap (secPullback hf hinter) p (x p q h (ρ ∘ α)) := rfl

private lemma pullbackChainMap_f_three_eq_smul {X : Scheme.{0}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ X} (hf : f ≫ sX = sX)
    (cov : FinAffineCover X) (hf_cov : ∀ i : Fin cov.m, cov.open_ i ≤ f ⁻¹ᵁ cov.open_ (id i))
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (lam : K)
    (h03 : ∀ α, x 0 3 ⟨rfl⟩ α = 0)
    (h12 : ∀ α, x 1 2 ⟨rfl⟩ α = 0)
    (v21 : ∀ α : Fin 2 → Fin cov.m, deRhamSec sX (cov.inter α) 2)
    (v30 : ∀ α : Fin 1 → Fin cov.m, deRhamSec sX (cov.inter α) 3)
    (hx21 : ∀ α, x 2 1 ⟨rfl⟩ α = v21 α)
    (hx30 : ∀ α, x 3 0 ⟨rfl⟩ α = v30 α)
    (h21 : ∀ α (hUU : cov.inter α ≤ f ⁻¹ᵁ cov.inter α),
      deRhamMap (secPullback hf hUU) 2 (v21 α) = lam • v21 α)
    (h30 : ∀ α (hUU : cov.inter α ≤ f ⁻¹ᵁ cov.inter α),
      deRhamMap (secPullback hf hUU) 3 (v30 α) = lam • v30 α) :
    let x' : (cechDeRhamComplex sX cov).obj 3 := x
    (pullbackChainMap hf cov cov id hf_cov).f 3 x' = lam • x' := by
  intro x'
  funext p q h α
  have hsum : p + q = 3 := h.down
  have hp3 : p ≤ 3 := by omega
  have hinter : cov.inter α ≤ f ⁻¹ᵁ cov.inter α := fun z hz => by
    rw [Scheme.Hom.mem_preimage]; simp only [FinAffineCover.inter, mem_opensInter] at hz ⊢
    intro m; exact hf_cov (α m) (hz m)
  have hstep : ((pullbackChainMap hf cov cov id hf_cov).f 3 x' : (cechDeRhamBicomplex sX cov).totObj 3) p q h α =
      deRhamMap (secPullback hf hinter) p (x p q h α) :=
    pullbackChainMap_f_apply hf cov cov id hf_cov 3 p q h x α hinter
  have hrhs : ((lam • x' : (cechDeRhamComplex sX cov).obj 3) : (cechDeRhamBicomplex sX cov).totObj 3) p q h α =
      lam • x p q h α := rfl
  change ((pullbackChainMap hf cov cov id hf_cov).f 3 x' : (cechDeRhamBicomplex sX cov).totObj 3) p q h α =
    ((lam • x' : (cechDeRhamComplex sX cov).obj 3) : (cechDeRhamBicomplex sX cov).totObj 3) p q h α
  rw [hstep, hrhs]
  interval_cases p
  · have hq3 : q = 3 := by omega
    subst hq3
    rw [h03, map_zero, smul_zero]
  · have hq2 : q = 2 := by omega
    subst hq2
    rw [h12, map_zero, smul_zero]
  · have hq1 : q = 1 := by omega
    subst hq1
    rw [hx21]
    exact h21 α hinter
  · have hq0 : q = 0 := by omega
    subst hq0
    rw [hx30]
    exact h30 α hinter

private lemma pullback_omegaR_cochain_abs (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (f : THScheme hH ⟶ THScheme hH) (hf : f ≫ sTH hH = sTH hH)
    (hf_cov : ∀ i : Fin (cov16 hH h6 hSmooth).m,
      (cov16 hH h6 hSmooth).open_ i ≤ f ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (id i))
    (lam : K)
    (h21 : ∀ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUj : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 2 (omegaSec hH hP4 i j k hUi hUj) = lam • omegaSec hH hP4 i j k hUi hUj)
    (h30 : ∀ (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 3 (tauSec hH hP4 i k hUi) = lam • tauSec hH hP4 i k hUi) :
    let x' : (cechDeRhamComplex (sTH hH) (cov16 hH h6 hSmooth)).obj 3 := omegaR_cochain hH hP4 h6 hSmooth
    (pullbackChainMap hf (cov16 hH h6 hSmooth) (cov16 hH h6 hSmooth) id hf_cov).f 3 x' = lam • x' :=
  pullbackChainMap_f_three_eq_smul hf (cov16 hH h6 hSmooth) hf_cov
    (omegaR_cochain hH hP4 h6 hSmooth) lam
    (omegaR_cochain_0_3 hH hP4 h6 hSmooth)
    (omegaR_cochain_1_2 hH hP4 h6 hSmooth)
    (fun α =>
      let h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
      let h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
      let h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
        (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
      omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k)
    (fun α => tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le (cov16 hH h6 hSmooth).open_ α 0))
    (fun α => omegaR_cochain_2_1 hH hP4 h6 hSmooth α)
    (omegaR_cochain_3_0 hH hP4 h6 hSmooth)
    (fun α hUU => h21 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) _ _ hUU)
    (fun α hUU => h30 (idxI (α 0)) (idxK (α 0)) _ hUU)

private lemma H_dR_pullback_mkH_three_eq_smul {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {f : X ⟶ X} (hf : f ≫ sX = sX)
    (cov : FinAffineCover X) (hcov : Nonempty (FinAffineCover X))
    (hf_cov : ∀ i : Fin cov.m, cov.open_ i ≤ f ⁻¹ᵁ cov.open_ (id i))
    (x : (cechDeRhamBicomplex sX cov).totObj 3)
    (hx : (cechDeRhamBicomplex sX cov).totD 3 x = 0) (r : K)
    (hfx : let x' : (cechDeRhamComplex sX cov).obj 3 := x
      (pullbackChainMap hf cov cov id hf_cov).f 3 x' = r • x') :
    H_dR_pullback hf hcov hcov 3 (mkH_dR_three sX cov hcov x hx) =
      r • mkH_dR_three sX cov hcov x hx := by
  unfold mkH_dR_three
  rw [H_dR_pullback_eq_pullbackChainMap hf hcov hcov cov cov id hf_cov 3,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ← map_smul]
  exact congrArg (H_dR_equiv sX hcov cov 3)
    (mapH_mkH_eq_smul (pullbackChainMap hf cov cov id hf_cov) 3 x hx r hfx)

private theorem H_dR_pullback_omegaR_eq_smul (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (f : THScheme hH ⟶ THScheme hH) (hf : f ≫ sTH hH = sTH hH)
    (hf_cov : ∀ i : Fin (cov16 hH h6 hSmooth).m,
      (cov16 hH h6 hSmooth).open_ i ≤ f ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (id i))
    (lam : K)
    (h21 : ∀ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUj : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 2 (omegaSec hH hP4 i j k hUi hUj) = lam • omegaSec hH hP4 i j k hUi hUj)
    (h30 : ∀ (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
      (hUi : letI := CyclicGradRing.gradedRing hH
        U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
      (hUU : U ≤ f ⁻¹ᵁ U),
      deRhamMap (secPullback hf hUU) 3 (tauSec hH hP4 i k hUi) = lam • tauSec hH hP4 i k hUi) :
    H_dR_pullback hf ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3
      (omegaR_class hH hP4 h6 hSmooth) =
    lam • omegaR_class hH hP4 h6 hSmooth :=
  H_dR_pullback_mkH_three_eq_smul (X := THScheme hH) (sX := sTH hH) (f := f) hf
    (cov16 hH h6 hSmooth) ⟨cov16 hH h6 hSmooth⟩ hf_cov
    (omegaR_cochain hH hP4 h6 hSmooth) (omegaR_cochain_closed hH hP4 h6 hSmooth) lam
    (pullback_omegaR_cochain_abs hH hP4 h6 hSmooth f hf hf_cov lam h21 h30)

/-- **Unified Diagonal-Automorphism Eigenvalue Theorem:**
If `φ : 𝒜 →+*ᵍ 𝒜` is a bijective `K`-linear graded automorphism scaling
`Z_s ↦ c_s Z_s`, `G_i ↦ cinv_i G_i`, `R ↦ μ R`, `∂_s R ↦ μ cinv_s ∂_s R`, `∂_i G_i ↦ cinv_i² ∂_i G_i`,
then `(Proj.map φ)^* [ω_R] = (μ * ∏ s, c_s) • [ω_R]` in `H³_{dR}(T_H / K)`! -/
theorem diagAut_pullback_omegaR (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (φ : CyclicGradRing.grade K H →+*ᵍ CyclicGradRing.grade K H)
    (hφ_irr : letI := CyclicGradRing.gradedRing hH
      HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H) ≤
        (HomogeneousIdeal.irrelevant (CyclicGradRing.grade K H)).map φ)
    (hφ_K : ∀ a : K, φ (CyclicGradRing.ofBase (MvPolynomial.C a)) =
      CyclicGradRing.ofBase (MvPolynomial.C a))
    (c cinv : Fin 5 → K) (hc : ∀ s, c s * cinv s = 1) (μ : K)
    (hZ : ∀ s, φ (Z_hom H s) = c s • Z_hom H s)
    (hG : ∀ i, φ (G_hom H i) = cinv i • G_hom H i)
    (hR : φ (R_hom H P4) = μ • R_hom H P4)
    (hdR : ∀ s, φ (R_deriv H P4 s) = (μ * cinv s) • R_deriv H P4 s)
    (hdG : ∀ i, φ (G_deriv H i i) = (cinv i * cinv i) • G_deriv H i i) :
    H_dR_pullback (projMap_comp_sTH hH hφ_irr hφ_K) ⟨cov16 hH h6 hSmooth⟩ ⟨cov16 hH h6 hSmooth⟩ 3
      (omegaR_class hH hP4 h6 hSmooth) =
    (μ * ∏ s : Fin 5, c s) • omegaR_class hH hP4 h6 hSmooth := by
  have hf_cov : ∀ i : Fin (cov16 hH h6 hSmooth).m,
      (cov16 hH h6 hSmooth).open_ i ≤ projMapTH hH φ hφ_irr ⁻¹ᵁ (cov16 hH h6 hSmooth).open_ (id i) := by
    let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
    intro α
    change Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H (idxI α) * Z_hom H (idxK α).castSucc) ≤
      Proj.basicOpen (CyclicGradRing.grade K H) (φ (G_hom H (idxI α) * Z_hom H (idxK α).castSucc))
    have hu : IsUnit (cinv (idxI α) * c (idxK α).castSucc) :=
      isUnit_iff_exists_inv.mpr ⟨c (idxI α) * cinv (idxK α).castSucc, by
        calc (cinv (idxI α) * c (idxK α).castSucc) * (c (idxI α) * cinv (idxK α).castSucc)
            = (c (idxI α) * cinv (idxI α)) * (c (idxK α).castSucc * cinv (idxK α).castSucc) := by ring
          _ = 1 := by rw [hc _, hc _, mul_one]⟩
    rw [map_mul, hG, hZ, smul_mul_smul_comm, basicOpen_smul_eq hH _ _ hu]
  exact H_dR_pullback_omegaR_eq_smul hH hP4 h6 hSmooth (projMapTH hH φ hφ_irr)
    (projMap_comp_sTH hH hφ_irr hφ_K) hf_cov (μ * ∏ s : Fin 5, c s)
    (fun i j k _ hUi hUj hUU => diagAut_pullback_omegaSec hH hP4 φ hφ_irr hφ_K c cinv hc μ hZ hG hR i j k hUi hUj hUU)
    (fun i k _ hUi hUU => diagAut_pullback_tauSec hH hP4 φ hφ_irr hφ_K c cinv hc μ hZ hG hR hdR hdG i k hUi hUU)

end EigenSec

end SmoothThreefoldProof

private theorem eigenDiagBundle_proof : EigenDiagBundle where
  irrelevant_le_map_of_bij := @irrelevant_le_map_of_bij
  projMap_comp_sTH := @projMap_comp_sTH
  diagAut_pullback_omegaR := fun {_ _ _} hH {_} hP4 h6 hSmooth φ hφ_irr hφ_K c cinv hc μ hZ hG hR hdR hdG _ =>
    diagAut_pullback_omegaR hH hP4 h6 hSmooth φ hφ_irr hφ_K c cinv hc μ hZ hG hR hdR hdG

end EigenDiagProof

end FptCechOmegaLift

theorem solution : FptCechOmegaLift.EigenDiagBundle :=
  FptCechOmegaLift.eigenDiagBundle_proof
