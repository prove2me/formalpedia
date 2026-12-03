-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_kaehler
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:35:15.924145+00:00
-- url     : https://prove2.me/submissions/c1eb9079-3d46-43f4-aef9-da9969a41720

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core
import Theorems.hex_d8.hex_a3.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_part1
import Theorems.hex_c2.hex_b9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_omega

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptGysinBindAlg

namespace FptGysinBindChart

private lemma kaehler_D_R1 (a : R1) :
    KaehlerDifferential.D K R1 a = derR1 a • KaehlerDifferential.D K R1 tParamR1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.kaehler_D_R1 a
private lemma derR1Poly_coeff (P : MvPolynomial (Fin 4) R1) (m : Fin 4 →₀ ℕ) :
    (derR1Poly P).coeff m = derR1 (P.coeff m) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_coeff P m
private lemma derR1Poly_isHomogeneous {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    (derR1Poly P).IsHomogeneous d :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_isHomogeneous hP
private lemma derR1Poly_map_K (P : MvPolynomial (Fin 4) K) :
    derR1Poly (MvPolynomial.map (algebraMap K R1) P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.derR1Poly_map_K P
private lemma z5Rect_castSucc (k j : Fin 4) : z5Rect k j.castSucc = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_castSucc k j
private lemma z5Rect_last (k : Fin 4) : z5Rect k 4 = uRect k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_last k
private lemma z5Rect_self (k : Fin 4) : z5Rect k k.castSucc = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.z5Rect_self k
private lemma D_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (dehom k P) =
      dehom k (derR1Poly P) • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
        ∑ j : Fin 4, dehom k (MvPolynomial.pderiv j P) •
          KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (coordRect k j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.D_dehom k P
private lemma euler_dehom (k : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) R1) (hP : P.IsHomogeneous d) :
    ∑ j : Fin 4, coordRect k j * dehom k (MvPolynomial.pderiv j P) = (d : Sec sU1xTK (rectOpen k)) * dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_dehom k P hP
private lemma GRect_castSucc (k j : Fin 4) :
    GRect k j.castSucc = dehom k (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.GRect_castSucc k j
private lemma GRect_last (k : Fin 4) : GRect k 4 = 3 * (uRect k) ^ 2 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.GRect_last k
private lemma uRect_cube_add_H (k : Fin 4) :
    (uRect k) ^ 3 + dehom k (MvPolynomial.map (algebraMap K R1) FptSymbols.genericH) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.uRect_cube_add_H k
private lemma euler_GRect (k : Fin 4) : ∑ s : Fin 5, v5Rect k s * GRect k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.euler_GRect k
private lemma sum_GRect_D_z5Rect (k : Fin 4) :
    ∑ s : Fin 5, GRect k s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.sum_GRect_D_z5Rect k
private lemma ftRect_one_eq (k : Fin 4) :
    ftRect k 1 = dehom k (polyCurveH (fun j => derR1 (zVarsR1 j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_part1.ftRect_one_eq k

private lemma sum_cRect_mul_GRect (k : Fin 4) :
    ∑ j : Fin 4, cRect k j * GRect k j.castSucc = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.sum_cRect_mul_GRect k
private lemma vol4EVal_rect_eq_zero (k : Fin 4) :
    vol4EVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.vol4EVal_rect_eq_zero k
private lemma vol4RVal_rect_eq_zero (k : Fin 4) (r : Fin 5) :
    vol4RVal (K := K) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.vol4RVal_rect_eq_zero k r
private lemma omegaTK3Rect_val (k : Fin 4) :
    (omegaTK3Rect k).1 =
      ∑ j : Fin 4, cRect k j •
        phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) j.castSucc :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.omegaTK3Rect_val k
private lemma GRect_smul_omegaTK3Rect (k : Fin 4) (r : Fin 5) :
    GRect k r • (omegaTK3Rect k).1 =
      phiFormVal (K := K) (v5Rect k) (fun s => KaehlerDifferential.D K _ (z5Rect k s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.GRect_smul_omegaTK3Rect k r
private lemma totDiff_omegaTK3Rect_eq_zero (k : Fin 4) :
    deRhamTotalDiff K (Sec sU1xTK (rectOpen k)) (omegaTK3Rect k).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{0}.totDiff_omegaTK3Rect_eq_zero k
private lemma deRhamAlgMap_smul.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (a : A) (x : DeRhamAlg K A) :
    deRhamAlgMap φ (a • x) = φ a • deRhamAlgMap φ x :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_smul φ a x
private lemma deRhamAlgMap_phiFormVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (phiFormVal (K := K) v ω r) =
      phiFormVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_phiFormVal φ v ω r
private lemma deRhamAlgMap_vol4EVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (v : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    deRhamAlgMap φ (vol4EVal (K := K) v ω) =
      vol4EVal (K := K) (φ ∘ v) (fun s => kaehlerMap φ (ω s)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_vol4EVal φ v ω
private lemma deRhamAlgMap_vol4RVal.{u} {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (φ : A →ₐ[K] B) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    deRhamAlgMap φ (vol4RVal (K := K) ω r) =
      vol4RVal (K := K) (fun s => kaehlerMap φ (ω s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_omega.{u}.deRhamAlgMap_vol4RVal φ ω r

theorem totDiff_dt_mul_smul_omegaTK3_of_span (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (f : Sec sU1xTK W)
    (hDf : ∃ (ft : Sec sU1xTK W) (fz : Fin 5 → Sec sU1xTK W),
      KaehlerDifferential.D K (Sec sU1xTK W) f =
        ft • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
          ∑ s : Fin 5, fz s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s))) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 := by
  let res := secRes sU1xTK hW
  let dt := ExteriorAlgebra.ι (Sec sU1xTK W) (KaehlerDifferential.D K (Sec sU1xTK W) (res (tRect k)))
  have hdt_sq : dt * dt = 0 := ExteriorAlgebra.ι_sq_zero _
  rw [deRhamTotalDiff_ι_mul, deRhamTotalDiff_ι_D, zero_mul, zero_sub, neg_eq_zero,
    deRhamTotalDiff_smul]
  have hdOm : deRhamTotalDiff K (Sec sU1xTK W) (deRhamMap res 3 (omegaTK3Rect k)).1 = 0 := by
    change deRhamTotalDiff K _ (deRhamAlgMap res (omegaTK3Rect k).1) = 0
    rw [← deRhamAlgMap_totalDiff, totDiff_omegaTK3Rect_eq_zero k, map_zero]
  rw [hdOm, smul_zero, add_zero]
  obtain ⟨ft, fz, hDf⟩ := hDf
  rw [dA, hDf, map_add, map_smul, map_sum, add_mul, mul_add]
  have hterm_t : dt * ((ft • dt) * (deRhamMap res 3 (omegaTK3Rect k)).1) = 0 := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, hdt_sq, zero_mul, smul_zero]
  rw [hterm_t, zero_add]
  -- Now show `(∑ fz s • dz_s) * Ω_{T_K} = 0` via pushforward of `vol4EVal_rect_eq_zero` and `vol4RVal_rect_eq_zero`!
  have hDz : (fun s => kaehlerMap res (KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s))) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)) :=
    funext fun s => kaehlerMap_D res (z5Rect k s)
  have hvolE : vol4EVal (K := K) (res ∘ v5Rect k)
      (fun s => KaehlerDifferential.D K _ (res (z5Rect k s))) = 0 := by
    rw [← hDz, ← deRhamAlgMap_vol4EVal res, vol4EVal_rect_eq_zero k, map_zero]
  have hvolR : ∀ r : Fin 5, vol4RVal (K := K)
      (fun s => KaehlerDifferential.D K _ (res (z5Rect k s))) r = 0 := fun r => by
    rw [← hDz, ← deRhamAlgMap_vol4RVal res, vol4RVal_rect_eq_zero k r, map_zero]
  have hOm_eq : (deRhamMap res 3 (omegaTK3Rect k)).1 =
      ∑ j : Fin 4, res (cRect k j) •
        phiFormVal (K := K) (res ∘ v5Rect k)
          (fun s => KaehlerDifferential.D K _ (res (z5Rect k s))) j.castSucc := by
    change deRhamAlgMap res (omegaTK3Rect k).1 = _
    rw [omegaTK3Rect_val, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [deRhamAlgMap_smul, deRhamAlgMap_phiFormVal, hDz]
  have hprod0 : (∑ s : Fin 5, ExteriorAlgebra.ι (Sec sU1xTK W)
        (fz s • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)))) *
      (deRhamMap res 3 (omegaTK3Rect k)).1 = 0 := by
    rw [hOm_eq, Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Algebra.mul_smul_comm]
    have hsum_eq : (∑ s : Fin 5, ExteriorAlgebra.ι (Sec sU1xTK W)
        (fz s • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)))) =
      ∑ s : Fin 5, fz s • ExteriorAlgebra.ι (Sec sU1xTK W)
        (KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s))) :=
      Finset.sum_congr rfl fun s _ => map_smul _ _ _
    have h1 := oneForm_mul_phiFormVal (K := K) (A := Sec sU1xTK W)
      (v := res ∘ v5Rect k)
      (ω := fun s => KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s))) fz j.castSucc
    rw [hsum_eq, h1, hvolE, hvolR j.castSucc, smul_zero, smul_zero, sub_zero, smul_zero]
  rw [hprod0, mul_zero]

/-- Every element of `TKChartRing k` lies in the `K`-subalgebra generated by `tkCoordAlg k` and `tkUAlg k`. -/
lemma tkChartRing_mem_adjoin (k : Fin 4) (b : TKChartRing k) :
    b ∈ Algebra.adjoin K (insert (tkUAlg k) (Set.range (tkCoordAlg k))) := by
  let S := Algebra.adjoin K (insert (tkUAlg k) (Set.range (tkCoordAlg k)))
  have hu : tkUAlg k ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hx : ∀ j : Fin 4, tkCoordAlg k j ∈ S := fun j =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hpoly : ∀ (d : ℕ) (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d),
      HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
        (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) ∈ S := by
    intro d P hP
    have hval : MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P =
        HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d
          (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
          (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hP) := by
      apply HomogeneousLocalization.val_injective
      change (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P).val =
        Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) P)
          (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
            Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
            Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)))
      rw [P.as_sum, map_sum, MvPolynomial.eval₂_sum]
      have hterm : ∀ m ∈ P.support,
          (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
              (MvPolynomial.monomial m (P.coeff m))).val =
            Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
        intro m hm
        have hdeg : ∑ i : Fin 4, m i = d := by
          have hw := hP (MvPolynomial.mem_support_iff.mp hm)
          rw [Finsupp.weight_apply, Finsupp.sum] at hw
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
          rw [← hw]
          exact (Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
            Finsupp.notMem_support_iff.mp hi)).symm
        rw [MvPolynomial.eval₂_monomial, HomogeneousLocalization.val_mul]
        have hc : (algebraMap K (TKChartRing k) (P.coeff m)).val =
            Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.C (P.coeff m))) 1 := rfl
        have hprod : (m.prod fun i e => tkCoordAlg k i ^ e).val =
            Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (m.prod fun i e => (MvPolynomial.X i) ^ e))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
          rw [Finsupp.prod, Finsupp.prod, map_prod]
          have hstep : ∀ s : Finset (Fin 4),
              (∏ i ∈ s, tkCoordAlg k i ^ m i).val =
                Localization.mk
                  (CyclicGradRing.ofBase (H := FptSymbols.genericH) (∏ i ∈ s, (MvPolynomial.X i) ^ m i))
                  (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ (∑ i ∈ s, m i),
                    Submonoid.pow_mem _ (Submonoid.mem_powers _) (∑ i ∈ s, m i)⟩ :
                    Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert i s hi ih =>
              rw [Finset.prod_insert hi, HomogeneousLocalization.val_mul, ih,
                Finset.prod_insert hi, Finset.sum_insert hi, map_mul]
              have hpow : (tkCoordAlg k i ^ m i).val =
                  Localization.mk
                    (CyclicGradRing.ofBase (H := FptSymbols.genericH) ((MvPolynomial.X i) ^ m i))
                    (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ m i,
                      Submonoid.pow_mem _ (Submonoid.mem_powers _) (m i)⟩ :
                      Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) := by
                rw [HomogeneousLocalization.val_pow, tkCoordAlg, HomogeneousLocalization.Away.mk,
                  HomogeneousLocalization.val_mk, Localization.mk_pow, map_pow]
                congr 1; apply Subtype.ext; simp [pow_one]
              rw [hpow, Localization.mk_mul]
              congr 1; apply Subtype.ext; exact (pow_add _ _ _).symm
          have hsup := hstep m.support
          have hsum_eq : ∑ i ∈ m.support, m i = d := by
            rw [← hdeg]
            exact Finset.sum_subset (Finset.subset_univ m.support) (fun i _ hi =>
              Finsupp.notMem_support_iff.mp hi)
          rw [hsum_eq] at hsup
          simpa only [map_prod] using hsup
        rw [hc, hprod, Localization.mk_mul, one_mul, ← map_mul, MvPolynomial.monomial_eq]
      have hsum_val : ∀ (s : Finset (Fin 4 →₀ ℕ)) (g : (Fin 4 →₀ ℕ) → TKChartRing k),
          (∑ m ∈ s, g m).val = ∑ m ∈ s, (g m).val := fun s g => by
        induction s using Finset.induction_on with
        | empty => simp [HomogeneousLocalization.val_zero]
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]
      rw [hsum_val]
      calc ∑ m ∈ P.support, (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k)
              (MvPolynomial.monomial m (P.coeff m))).val
          = ∑ m ∈ P.support, Localization.mk
              (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.monomial m (P.coeff m)))
              (⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ d,
                Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ :
                Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))) :=
            Finset.sum_congr rfl hterm
        _ = _ := by
            clear hterm hP
            induction P.support using Finset.induction_on with
            | empty => simp [Localization.mk_zero]
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Localization.add_mk_self]
    rw [← hval]
    clear hval hP
    induction P using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.eval₂_C]; exact S.algebraMap_mem c
    | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact S.add_mem hp hq
    | mul_X p j ih => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact S.mul_mem ih (hx j)
  -- Express `b = mk x / x_k^d`, split `x = ofBase x.p0 + u * ofBase x.p1 + u^2 * ofBase x.p2`!
  obtain ⟨y, rfl⟩ := HomogeneousLocalization.mk_surjective b
  rcases y with ⟨deg, ⟨num, hnum⟩, ⟨den, hden⟩, hmem_den⟩
  rcases hmem_den with ⟨n, hn⟩
  dsimp only at hn
  have hdeg_eq : deg = n := by
    have h1 : den.p0.IsHomogeneous deg := hden.1
    have hp0 : den.p0 = (MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n := by
      have hval := congrArg CyclicGradRing.p0 hn.symm
      rw [← map_pow] at hval
      exact hval
    rw [hp0] at h1
    have hcoeff : ((MvPolynomial.X k : MvPolynomial (Fin 4) K) ^ n).coeff (Finsupp.single k n) ≠ 0 := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      exact one_ne_zero
    have hw := h1 hcoeff
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), Pi.one_apply, smul_eq_mul, mul_one] at hw
    exact hw.symm
  subst deg
  rcases hnum with ⟨hc0, hc1, hc2⟩
  let mk0 : TKChartRing k :=
    HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) n
      (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p0)
      (by simpa [ofBaseGraded] using ofBaseGraded.map_mem hc0)
  let mk1 : TKChartRing k :=
    if h2 : 2 ≤ n then
      tkUAlg k * HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (n - 2)
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p1)
        (by
          have hp1 : num.p1.IsHomogeneous (n - 2) := by simpa [h2] using hc1
          simpa [ofBaseGraded] using ofBaseGraded.map_mem hp1)
    else 0
  let mk2 : TKChartRing k :=
    if h4 : 4 ≤ n then
      tkUAlg k ^ 2 * HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) (n - 4)
        (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p2)
        (by
          have hp2 : num.p2.IsHomogeneous (n - 4) := by simpa [h4] using hc2
          simpa [ofBaseGraded] using ofBaseGraded.map_mem hp2)
    else 0
  have hmem0 : mk0 ∈ S := hpoly n num.p0 hc0
  have hmem1 : mk1 ∈ S := by
    dsimp only [mk1]; split_ifs with h2
    · have hp1 : num.p1.IsHomogeneous (n - 2) := by simpa [h2] using hc1
      exact S.mul_mem hu (hpoly (n - 2) num.p1 hp1)
    · exact S.zero_mem
  have hmem2 : mk2 ∈ S := by
    dsimp only [mk2]; split_ifs with h4
    · have hp2 : num.p2.IsHomogeneous (n - 4) := by simpa [h4] using hc2
      exact S.mul_mem (S.pow_mem hu 2) (hpoly (n - 4) num.p2 hp2)
    · exact S.zero_mem
  let Pxk : Submonoid (CyclicGradRing K FptSymbols.genericH) :=
    Submonoid.powers (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
  let denPow : Pxk := ⟨(CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)) ^ n, ⟨n, rfl⟩⟩
  have heq : HomogeneousLocalization.mk
      (⟨n, ⟨num, ⟨hc0, hc1, hc2⟩⟩, ⟨den, hden⟩, ⟨n, hn⟩⟩ :
        HomogeneousLocalization.NumDenSameDeg TKGrad Pxk) =
      mk0 + mk1 + mk2 := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_add, HomogeneousLocalization.val_add, HomogeneousLocalization.val_mk]
    have hnum_eq : num =
        CyclicGradRing.ofBase num.p0 +
        uTK * CyclicGradRing.ofBase num.p1 +
        uTK ^ 2 * CyclicGradRing.ofBase num.p2 := by
      apply CyclicGradRing.ext <;> simp [uTK, CyclicGradRing.ofBase, CyclicGradRing.uGen, sq]
    have hv0 : mk0.val = Localization.mk (CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p0) denPow :=
      HomogeneousLocalization.val_mk _
    have hv1 : mk1.val = Localization.mk (uTK * CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p1) denPow := by
      dsimp only [mk1]; split_ifs with h2
      · rw [HomogeneousLocalization.val_mul, tkUAlg, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk,
          HomogeneousLocalization.val_mk, Localization.mk_mul]
        congr 1; apply Subtype.ext
        change _ ^ 2 * _ ^ (n - 2) = _ ^ n
        rw [← pow_add, Nat.add_sub_of_le h2]
      · have hp10 : num.p1 = 0 := by simpa [h2] using hc1
        rw [hp10, map_zero, mul_zero, Localization.mk_zero, HomogeneousLocalization.val_zero]
    have hv2 : mk2.val = Localization.mk (uTK ^ 2 * CyclicGradRing.ofBase (H := FptSymbols.genericH) num.p2) denPow := by
      dsimp only [mk2]; split_ifs with h4
      · rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, tkUAlg,
          HomogeneousLocalization.Away.mk, HomogeneousLocalization.Away.mk,
          HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk,
          Localization.mk_pow, Localization.mk_mul]
        congr 1; apply Subtype.ext
        change (_ ^ 2) ^ 2 * _ ^ (n - 4) = _ ^ n
        rw [← pow_mul, ← pow_add, Nat.add_sub_of_le h4]
      · have hp20 : num.p2 = 0 := by simpa [h4] using hc2
        rw [hp20, map_zero, mul_zero, Localization.mk_zero, HomogeneousLocalization.val_zero]
    rw [hv0, hv1, hv2, Localization.add_mk_self, Localization.add_mk_self, ← hnum_eq]
    congr 1; apply Subtype.ext; exact hn.symm
  rw [heq]
  exact S.add_mem (S.add_mem hmem0 hmem1) hmem2

/-- Every element of `Sec sU1xTK (rectOpen k)` has `D a` in `span {D tRect k, D (z5Rect k s)}`. -/
theorem kaehler_span_rectOpen (k : Fin 4) (a : Sec sU1xTK (rectOpen k)) :
    ∃ (at_ : Sec sU1xTK (rectOpen k)) (az : Fin 5 → Sec sU1xTK (rectOpen k)),
      KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (tRect k) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK (rectOpen k)) (z5Rect k s) := by
  let A := Sec sU1xTK (rectOpen k)
  let M : Submodule A (KaehlerDifferential K A) :=
    Submodule.span A (insert (KaehlerDifferential.D K A (tRect k))
      (Set.range fun s : Fin 5 => KaehlerDifferential.D K A (z5Rect k s)))
  suffices hmem : KaehlerDifferential.D K A a ∈ M by
    rw [Submodule.mem_span_insert] at hmem
    obtain ⟨at_, y, hy, hyeq⟩ := hmem
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨at_, c, ?_⟩
    have hsum : (c.sum fun i a => a • KaehlerDifferential.D K A (z5Rect k i)) =
        ∑ s : Fin 5, c s • KaehlerDifferential.D K A (z5Rect k s) :=
      Finsupp.sum_fintype c _ (fun _ => zero_smul _ _)
    rw [hyeq, ← hc, hsum]
  -- Show `{x : A | D x ∈ M}` is a `K`-subalgebra containing `fromR1 k` and `fromTK k`!
  let subA : Subalgebra K A :=
    { carrier := {x : A | KaehlerDifferential.D K A x ∈ M}
      mul_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x * y) ∈ M
        rw [Derivation.leibniz]
        exact M.add_mem (M.smul_mem x hy) (M.smul_mem y hx)
      one_mem' := by change KaehlerDifferential.D K A 1 ∈ M; rw [Derivation.map_one_eq_zero]; exact M.zero_mem
      add_mem' := fun {x y} hx hy => by
        change KaehlerDifferential.D K A (x + y) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change KaehlerDifferential.D K A 0 ∈ M; rw [map_zero]; exact M.zero_mem
      algebraMap_mem' := fun c => by
        change KaehlerDifferential.D K A (algebraMap K A c) ∈ M
        rw [Derivation.map_algebraMap]; exact M.zero_mem }
  have hR1 : ∀ r : R1, fromR1 k r ∈ subA := fun r => by
    change KaehlerDifferential.D K A (fromR1 k r) ∈ M
    rw [← kaehlerMap_D, kaehler_D_R1, kaehlerMap_smul, kaehlerMap_D]
    exact M.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  have hTK : ∀ b : TKChartRing k, fromTK k b ∈ subA := by
    intro b
    have hb := tkChartRing_mem_adjoin k b
    refine Algebra.adjoin_induction ?_ (fun c => by rw [AlgHom.commutes]; exact subA.algebraMap_mem c)
      (fun x y _ _ hx hy => by rw [map_add]; exact subA.add_mem hx hy)
      (fun x y _ _ hx hy => by rw [map_mul]; exact subA.mul_mem hx hy) hb
    rintro x (rfl | ⟨j, rfl⟩)
    · change KaehlerDifferential.D K A (uRect k) ∈ M
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨4, rfl⟩)
    · change KaehlerDifferential.D K A (coordRect k j) ∈ M
      exact Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨j.castSucc, congrArg (KaehlerDifferential.D K A) (z5Rect_castSucc k j)⟩)
  -- By `prodDataU1xTK.rect_bij`, `Sec (curveU1.ι ≫ sC) ⊤ ⊗[K] Sec sTK (tkOpen4 k) ↠ Sec sU1xTK (rectOpen k)`!
  have hbij := prodDataU1xTK.rect_bij (curveU1Cover1.isAffine 0) (isAffineOpen_tkOpen4 k)
  obtain ⟨t, ht⟩ := hbij.2 a
  rw [← ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul u v =>
    have htmul : Algebra.TensorProduct.lift
        (secPullback prodDataU1xTK.h₁ (prodRect_le_fst _ _ ⊤ (tkOpen4 k)))
        (secPullback prodDataU1xTK.h₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)))
        (fun _ _ => Commute.all _ _) (u ⊗ₜ[K] v) =
        fromR1 k (r1SecEquiv.symm u) * fromTK k ((tkChartSecEquiv k).symm v) := by
      rw [Algebra.TensorProduct.lift_tmul]
      change secPullback prodDataU1xTK.h₁ (prodRect_le_fst _ _ ⊤ (tkOpen4 k)) u *
          secPullback prodDataU1xTK.h₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) v =
        secPullback prodDataU1xTK.h₁ (prodRect_le_fst _ _ ⊤ (tkOpen4 k)) (r1SecEquiv (r1SecEquiv.symm u)) *
          secPullback prodDataU1xTK.h₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) (tkChartSecEquiv k ((tkChartSecEquiv k).symm v))
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; rfl
    rw [htmul]
    exact subA.mul_mem (hR1 _) (hTK _)
  | add t₁ t₂ h1 h2 =>
    rw [map_add]; exact subA.add_mem h1 h2

/-- On ANY basic affine open `W ≤ rectOpen k` (`IsLocalization.Away g`), every `a : Sec sU1xTK W`
has `D a` in `span {D (res tRect), D (res (z5Rect s))}`! -/
theorem kaehler_span_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens} (hW : W ≤ rectOpen k)
    (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK W))
    (a : Sec sU1xTK W) :
    ∃ (at_ : Sec sU1xTK W) (az : Fin 5 → Sec sU1xTK W),
      KaehlerDifferential.D K (Sec sU1xTK W) a =
        at_ • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k)) +
          ∑ s : Fin 5, az s • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (z5Rect k s)) := by
  let res := secRes sU1xTK hW
  let _ : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := res.toRingHom.toAlgebra
  have _ : IsLocalization.Away g (Sec sU1xTK W) := hloc
  obtain ⟨⟨num, ⟨_, ⟨n, rfl⟩⟩⟩, hgn⟩ := IsLocalization.surj (Submonoid.powers g) a
  have hgn' : a * res (g ^ n) = res num := hgn
  have hug : IsUnit (res g) := IsLocalization.Away.algebraMap_isUnit (S := Sec sU1xTK W) g
  have hugn : IsUnit (res (g ^ n)) := by rw [map_pow]; exact hug.pow n
  have hDrel := congrArg (KaehlerDifferential.D K (Sec sU1xTK W)) hgn'
  rw [Derivation.leibniz] at hDrel
  have hDres : ∀ x : Sec sU1xTK (rectOpen k),
      ∃ (xt : Sec sU1xTK W) (xz : Fin 5 → Sec sU1xTK W),
        KaehlerDifferential.D K (Sec sU1xTK W) (res x) =
          xt • KaehlerDifferential.D K (Sec sU1xTK W) (res (tRect k)) +
            ∑ s : Fin 5, xz s • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)) := by
    intro x
    obtain ⟨xt, xz, hx⟩ := kaehler_span_rectOpen k x
    refine ⟨res xt, fun s => res (xz s), ?_⟩
    rw [← kaehlerMap_D res x, hx, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by rw [kaehlerMap_smul, kaehlerMap_D]
  obtain ⟨nt, nz, hDnum⟩ := hDres num
  obtain ⟨gt, gz, hDgn⟩ := hDres (g ^ n)
  have hDa_mul : res (g ^ n) • KaehlerDifferential.D K (Sec sU1xTK W) a =
      (nt - a * gt) • KaehlerDifferential.D K (Sec sU1xTK W) (res (tRect k)) +
        ∑ s : Fin 5, (nz s - a * gz s) • KaehlerDifferential.D K (Sec sU1xTK W) (res (z5Rect k s)) := by
    have h1 := eq_sub_of_add_eq' hDrel
    rw [hDnum, hDgn, smul_add, Finset.smul_sum] at h1
    simp only [smul_smul, sub_smul, Finset.sum_sub_distrib] at h1 ⊢
    rw [h1]; abel
  have hinv := congrArg (fun ω => hugn.unit⁻¹.1 • ω) hDa_mul
  rw [smul_smul, isUnit_inv_mul hugn, one_smul, smul_add, Finset.smul_sum, smul_smul] at hinv
  refine ⟨hugn.unit⁻¹.1 * (nt - a * gt), fun s => hugn.unit⁻¹.1 * (nz s - a * gz s), ?_⟩
  rw [hinv]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by rw [smul_smul]

/-- **Universal Closedness on Basic Opens (`d(dt ∧ f • Ω_{T_K}) = 0`):**
holds for ANY `f : Sec sU1xTK W` on ANY open `W` that is a localization of `rectOpen k` away from some `g`! -/
theorem totDiff_dt_mul_smul_omegaTK3_of_isLocalization (k : Fin 4) {W : U1_x_TK.Opens}
    (hW : W ≤ rectOpen k) (g : Sec sU1xTK (rectOpen k))
    (hloc : letI : Algebra (Sec sU1xTK (rectOpen k)) (Sec sU1xTK W) := (secRes sU1xTK hW).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK W))
    (f : Sec sU1xTK W) :
    deRhamTotalDiff K (Sec sU1xTK W)
      (ExteriorAlgebra.ι (Sec sU1xTK W)
          (KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hW (tRect k))) *
        (f • (deRhamMap (secRes sU1xTK hW) 3 (omegaTK3Rect k)).1)) = 0 :=
  totDiff_dt_mul_smul_omegaTK3_of_span k hW f (kaehler_span_of_isLocalization k hW g hloc f)

end FptGysinBindChart

end

theorem solution : FptGysinBindChart.GysinBindChartKaehlerBundle where
  totDiff_dt_mul_smul_omegaTK3_of_span := FptGysinBindChart.totDiff_dt_mul_smul_omegaTK3_of_span
  tkChartRing_mem_adjoin := FptGysinBindChart.tkChartRing_mem_adjoin
  kaehler_span_rectOpen := FptGysinBindChart.kaehler_span_rectOpen
  kaehler_span_of_isLocalization := FptGysinBindChart.kaehler_span_of_isLocalization
  totDiff_dt_mul_smul_omegaTK3_of_isLocalization := FptGysinBindChart.totDiff_dt_mul_smul_omegaTK3_of_isLocalization
