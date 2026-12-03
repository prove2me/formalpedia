-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_trans
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:55.304165+00:00
-- url     : https://prove2.me/submissions/88e75eaf-3685-4817-a70b-73ecd1f9947b

import Definitions.hex_24.hex_da.Def_HodgeComputerFPT_GysinBindChart_Core
import Theorems.hex_d8.hex_a3.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_part1
import Theorems.hex_c2.hex_b9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_omega
import Theorems.hex_df.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindChart_scale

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

private lemma phiFormVal_scale {A : Type*} [CommRing A] [Algebra K A] (L : A) (z : Fin 5 → A) (r : Fin 5) :
    phiFormVal (K := K)
      (fun m => (wt5 m : A) * (L ^ wt5 m * z m))
      (fun s => KaehlerDifferential.D K A (L ^ wt5 s * z s)) r =
    L ^ (6 - wt5 r) •
      phiFormVal (K := K)
        (fun m => (wt5 m : A) * z m)
        (fun s => KaehlerDifferential.D K A (z s)) r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindChart_scale.phiFormVal_scale L z r

private def mkRectTransDataAux (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) : RectTransData k ℓ hk hℓ := by
  have hov := tkChart_overlap k ℓ
  have hW_tk : W ≤ prodDataU1xTK.π₂ ⁻¹ᵁ (tkOpen4 k ⊓ tkOpen4 ℓ) := by
    rw [Scheme.Hom.preimage_inf, ← rectOpen_eq_preimage k, ← rectOpen_eq_preimage ℓ]
    exact le_inf hk hℓ
  let pb := secPullback prodDataU1xTK.h₂ hW_tk
  let L : (Sec sU1xTK W)ˣ := rectTransUnit k ℓ hk hℓ
  have hpb_k : ∀ a : TKChartRing k,
      secRes sU1xTK hk (fromTK k a) = pb (secRes sTK inf_le_left (tkChartSecEquiv k a)) := fun a => by
    have h1 : prodDataU1xTK.π₂.appLE (tkOpen4 k) (rectOpen k) (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) ≫
        U1_x_TK.presheaf.map (homOfLE hk).op =
        prodDataU1xTK.π₂.appLE (tkOpen4 k) W (hk.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 k))) :=
      Scheme.Hom.appLE_map prodDataU1xTK.π₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 k)) (homOfLE hk).op
    have h2 : T_K.presheaf.map (homOfLE (inf_le_left : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 k)).op ≫
        prodDataU1xTK.π₂.appLE (tkOpen4 k ⊓ tkOpen4 ℓ) W hW_tk =
        prodDataU1xTK.π₂.appLE (tkOpen4 k) W (hk.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 k))) :=
      Scheme.Hom.map_appLE prodDataU1xTK.π₂ hW_tk (homOfLE inf_le_left).op
    exact congrArg (fun f : T_K.presheaf.obj (Opposite.op (tkOpen4 k)) ⟶ U1_x_TK.presheaf.obj (Opposite.op W) =>
      f.hom (tkChartSecEquiv k a)) (h1.trans h2.symm)
  have hpb_ℓ : ∀ b : TKChartRing ℓ,
      secRes sU1xTK hℓ (fromTK ℓ b) = pb (secRes sTK inf_le_right (tkChartSecEquiv ℓ b)) := fun b => by
    have h1 : prodDataU1xTK.π₂.appLE (tkOpen4 ℓ) (rectOpen ℓ) (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ)) ≫
        U1_x_TK.presheaf.map (homOfLE hℓ).op =
        prodDataU1xTK.π₂.appLE (tkOpen4 ℓ) W (hℓ.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ))) :=
      Scheme.Hom.appLE_map prodDataU1xTK.π₂ (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ)) (homOfLE hℓ).op
    have h2 : T_K.presheaf.map (homOfLE (inf_le_right : tkOpen4 k ⊓ tkOpen4 ℓ ≤ tkOpen4 ℓ)).op ≫
        prodDataU1xTK.π₂.appLE (tkOpen4 k ⊓ tkOpen4 ℓ) W hW_tk =
        prodDataU1xTK.π₂.appLE (tkOpen4 ℓ) W (hℓ.trans (prodRect_le_snd _ _ ⊤ (tkOpen4 ℓ))) :=
      Scheme.Hom.map_appLE prodDataU1xTK.π₂ hW_tk (homOfLE inf_le_right).op
    exact congrArg (fun f : T_K.presheaf.obj (Opposite.op (tkOpen4 ℓ)) ⟶ U1_x_TK.presheaf.obj (Opposite.op W) =>
      f.hom (tkChartSecEquiv ℓ b)) (h1.trans h2.symm)
  have hcoord : ∀ j : Fin 4,
      secRes sU1xTK hℓ (coordRect ℓ j) = L.1 * secRes sU1xTK hk (coordRect k j) := fun j => by
    dsimp only [coordRect]; rw [hpb_ℓ, hpb_k, hov.2.1 j, map_mul]; rfl
  have hu : secRes sU1xTK hℓ (uRect ℓ) = L.1 ^ 2 * secRes sU1xTK hk (uRect k) := by
    dsimp only [uRect]; rw [hpb_ℓ, hpb_k, hov.2.2, map_mul, map_pow]; rfl
  have hdehom : ∀ {d : ℕ} (P : MvPolynomial (Fin 4) R1), P.IsHomogeneous d →
      secRes sU1xTK hℓ (dehom ℓ P) = L.1 ^ d * secRes sU1xTK hk (dehom k P) := by
    intro d P hP
    rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : ∑ j ∈ m.support, m j = d := by
      have hw := hP (MvPolynomial.mem_support_iff.mp hm)
      rw [Finsupp.weight_apply, Finsupp.sum] at hw
      simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hw
    rw [dehom, dehom, MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂Hom_monomial,
      map_mul, map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [fromR1_eq_on_overlap k ℓ hk hℓ (P.coeff m)]
    have hprod : secRes sU1xTK hℓ (m.prod fun j e => coordRect ℓ j ^ e) =
        L.1 ^ d * secRes sU1xTK hk (m.prod fun j e => coordRect k j ^ e) := by
      rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
      have hterm : ∀ j ∈ m.support,
          secRes sU1xTK hℓ (coordRect ℓ j ^ m j) =
            L.1 ^ m j * secRes sU1xTK hk (coordRect k j ^ m j) := fun j _ => by
        rw [map_pow, map_pow, hcoord j, mul_pow]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
    rw [hprod]; ring
  have ht : secRes sU1xTK hℓ (tRect ℓ) = secRes sU1xTK hk (tRect k) :=
    (fromR1_eq_on_overlap k ℓ hk hℓ tParamR1).symm
  have hz5 : ∀ s : Fin 5,
      secRes sU1xTK hℓ (z5Rect ℓ s) = L.1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s) := fun s => by
    fin_cases s
    · simpa [z5Rect, wt5] using hcoord 0
    · simpa [z5Rect, wt5] using hcoord 1
    · simpa [z5Rect, wt5] using hcoord 2
    · simpa [z5Rect, wt5] using hcoord 3
    · simpa [z5Rect, wt5] using hu
  have hQ1 : Q1_R1.IsHomogeneous 2 := polyQ1_isHomogeneous zVarsR1
  have hQ2 : Q2_R1.IsHomogeneous 2 := polyQ2_isHomogeneous zVarsR1
  have hh : h_R1.IsHomogeneous 3 := polyCurveH_isHomogeneous zVarsR1
  have hg2 : g2_R1.IsHomogeneous 4 := polyG2_isHomogeneous zVarsR1
  have hAB : (A_R1 - B_R1).IsHomogeneous 3 :=
    (polyA_isHomogeneous zVarsR1).sub (polyB_isHomogeneous zVarsR1)
  have hf : ∀ m : Fin 6,
      secRes sU1xTK hℓ (fRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (fRect k m) := fun m => by
    fin_cases m
    · exact hdehom Q2_R1 hQ2
    · exact hdehom h_R1 hh
    · change secRes sU1xTK hℓ (uRect ℓ + dehom ℓ Q1_R1) =
        L.1 ^ 2 * secRes sU1xTK hk (uRect k + dehom k Q1_R1)
      rw [map_add, map_add, hu, hdehom Q1_R1 hQ1]; ring
    · change secRes sU1xTK hℓ ((uRect ℓ) ^ 2 - uRect ℓ * dehom ℓ Q1_R1 + (dehom ℓ Q1_R1) ^ 2) =
        L.1 ^ 4 * secRes sU1xTK hk ((uRect k) ^ 2 - uRect k * dehom k Q1_R1 + (dehom k Q1_R1) ^ 2)
      simp only [map_add, map_sub, map_mul, map_pow, hu, hdehom Q1_R1 hQ1]; ring
    · exact hdehom g2_R1 hg2
    · exact hdehom (A_R1 - B_R1) hAB
  have hft : ∀ m : Fin 6,
      secRes sU1xTK hℓ (ftRect ℓ m) = L.1 ^ gysinWt m * secRes sU1xTK hk (ftRect k m) := fun m => by
    fin_cases m
    · exact hdehom _ (derR1Poly_isHomogeneous hQ2)
    · exact hdehom _ (derR1Poly_isHomogeneous hh)
    · exact hdehom _ (derR1Poly_isHomogeneous hQ1)
    · change secRes sU1xTK hℓ ((2 * dehom ℓ Q1_R1 - uRect ℓ) * dehom ℓ (derR1Poly Q1_R1)) =
        L.1 ^ 4 * secRes sU1xTK hk ((2 * dehom k Q1_R1 - uRect k) * dehom k (derR1Poly Q1_R1))
      simp only [map_mul, map_sub, map_ofNat, hu, hdehom Q1_R1 hQ1,
        hdehom _ (derR1Poly_isHomogeneous hQ1)]; ring
    · exact hdehom _ (derR1Poly_isHomogeneous hg2)
    · exact hdehom _ (derR1Poly_isHomogeneous hAB)
  have hG : ∀ s : Fin 5,
      secRes sU1xTK hℓ (GRect ℓ s) = L.1 ^ (6 - wt5 s) * secRes sU1xTK hk (GRect k s) := by
    intro s
    refine Fin.lastCases ?_ (fun j => ?_) s
    · change secRes sU1xTK hℓ (3 * (uRect ℓ) ^ 2) =
        L.1 ^ 4 * secRes sU1xTK hk (3 * (uRect k) ^ 2)
      simp only [map_mul, map_pow, map_ofNat, hu]; ring
    · rw [GRect_castSucc, GRect_castSucc]
      have hpd_K : (MvPolynomial.pderiv j FptSymbols.genericH).IsHomogeneous 5 := by
        intro m hm
        rw [MvPolynomial.coeff_pderiv] at hm
        have hne : FptSymbols.genericH.coeff (m + Finsupp.single j 1) ≠ 0 :=
          fun h0 => hm (by rw [h0, zero_mul])
        have hw := genericH_isHomogeneous hne
        rw [map_add] at hw
        have h1 : Finsupp.weight (1 : Fin 4 → ℕ) (Finsupp.single j 1) = 1 := by
          simp [Finsupp.weight_apply]
        rw [h1] at hw
        omega
      have hpd : (MvPolynomial.map (algebraMap K R1) (MvPolynomial.pderiv j FptSymbols.genericH)).IsHomogeneous 5 :=
        hpd_K.map (algebraMap K R1)
      have hw : 6 - wt5 j.castSucc = 5 := by fin_cases j <;> decide
      rw [hw]
      exact hdehom _ hpd
  have hOm : deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ) =
      deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k) := by
    apply Subtype.ext
    -- Show `G_ℓ j • (res_ℓ Ω_ℓ) = G_ℓ j • (res_k Ω_k)` for all `j : Fin 4`, then sum against `c_ℓ j`!
    have hmul : ∀ j : Fin 4,
        secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1 =
        secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1 := by
      intro j
      change secRes sU1xTK hℓ (GRect ℓ j.castSucc) • deRhamAlgMap (secRes sU1xTK hℓ) (omegaTK3Rect ℓ).1 =
        secRes sU1xTK hℓ (GRect ℓ j.castSucc) • deRhamAlgMap (secRes sU1xTK hk) (omegaTK3Rect k).1
      rw [← deRhamAlgMap_smul, GRect_smul_omegaTK3Rect ℓ j.castSucc, deRhamAlgMap_phiFormVal]
      have hLHS : phiFormVal (K := K) (secRes sU1xTK hℓ ∘ v5Rect ℓ)
          (fun s => kaehlerMap (secRes sU1xTK hℓ) (KaehlerDifferential.D K _ (z5Rect ℓ s))) j.castSucc =
          phiFormVal (K := K)
            (fun m => (wt5 m : _) * (L.1 ^ wt5 m * secRes sU1xTK hk (z5Rect k m)))
            (fun s => KaehlerDifferential.D K _ (L.1 ^ wt5 s * secRes sU1xTK hk (z5Rect k s))) j.castSucc := by
        congr 1
        · funext m; simp only [Function.comp_apply, v5Rect, map_mul, map_natCast, hz5 m]
        · funext s; rw [kaehlerMap_D, hz5 s]
      rw [hLHS, phiFormVal_scale L.1 (fun s => secRes sU1xTK hk (z5Rect k s)) j.castSucc,
        hG j.castSucc, mul_smul, ← deRhamAlgMap_smul, GRect_smul_omegaTK3Rect k j.castSucc,
        deRhamAlgMap_phiFormVal]
      congr 2
      · funext m; simp only [Function.comp_apply, v5Rect, map_mul, map_natCast]
      · funext s; exact (kaehlerMap_D (secRes sU1xTK hk) (z5Rect k s)).symm
    have hsum1 : ∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) * secRes sU1xTK hℓ (GRect ℓ j.castSucc) = 1 := by
      simp only [← map_mul, ← map_sum, sum_cRect_mul_GRect ℓ, map_one]
    calc (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1
        = (1 : Sec sU1xTK W) • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1 := (one_smul _ _).symm
      _ = (∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) * secRes sU1xTK hℓ (GRect ℓ j.castSucc)) •
            (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1 := by rw [hsum1]
      _ = ∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) •
            (secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hℓ) 3 (omegaTK3Rect ℓ)).1) := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => mul_smul _ _ _
      _ = ∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) •
            (secRes sU1xTK hℓ (GRect ℓ j.castSucc) • (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1) :=
          Finset.sum_congr rfl fun j _ => by rw [hmul j]
      _ = (∑ j : Fin 4, secRes sU1xTK hℓ (cRect ℓ j) * secRes sU1xTK hℓ (GRect ℓ j.castSucc)) •
            (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1 := by
          rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm
      _ = (deRhamMap (secRes sU1xTK hk) 3 (omegaTK3Rect k)).1 := by rw [hsum1, one_smul]
  exact ⟨L, hcoord, hu, hdehom, ht, hz5, hf, hft, hG, hOm⟩

end FptGysinBindChart

end

theorem solution : FptGysinBindChart.GysinBindChartTransBundle where
  coord_eq := fun k ℓ {_} hk hℓ j => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).coord_eq j
  u_eq := fun k ℓ {_} hk hℓ => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).u_eq
  dehom_eq := fun k ℓ {_} hk hℓ {_} P hP => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).dehom_eq P hP
  t_eq := fun k ℓ {_} hk hℓ => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).t_eq
  z5_eq := fun k ℓ {_} hk hℓ s => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).z5_eq s
  f_eq := fun k ℓ {_} hk hℓ m => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).f_eq m
  ft_eq := fun k ℓ {_} hk hℓ m => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).ft_eq m
  G_eq := fun k ℓ {_} hk hℓ s => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).G_eq s
  omegaTK_eq := fun k ℓ {_} hk hℓ => (FptGysinBindChart.mkRectTransDataAux k ℓ hk hℓ).omegaTK_eq
