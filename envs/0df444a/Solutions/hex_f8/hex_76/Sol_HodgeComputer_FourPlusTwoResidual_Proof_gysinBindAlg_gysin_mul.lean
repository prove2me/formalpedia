-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_gysin_mul
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:21:10.467822+00:00
-- url     : https://prove2.me/submissions/90fb12c6-a9ad-43da-a219-b273ff0d3a45

import Definitions.hex_23.hex_42.Def_HodgeComputerFPT_GysinBindAlg_Core
import Theorems.hex_cd.hex_d8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_ext5_alg
import Theorems.hex_bc.hex_f1.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindAlg_cov_mul

set_option autoImplicit false

noncomputable section

namespace FptGysinBindAlg

open HodgeComputer.CechDeRham FptCech

universe u v

private lemma eps5_of_not_injective {y : Fin 5 → Fin 5} (hy : ¬ Function.Injective y) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_of_not_injective hy

private lemma eps5_eq_zero_of_eq {y : Fin 5 → Fin 5} {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5 y = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_eq_zero_of_eq hab hy

private lemma eps5_comp_perm (y : Fin 5 → Fin 5) (σ : Equiv.Perm (Fin 5)) :
    eps5 (y ∘ σ) = (Equiv.Perm.sign σ : ℤ) * eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_comp_perm y σ

private lemma eps5_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5 (y ∘ Equiv.swap a b) = -eps5 y :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, 0}.eps5_swap y hab

private lemma eps5_plucker6 {A : Type v} [CommRing A] (u : Fin 5 → A) (a : Fin 6 → Fin 5) :
    ∑ k : Fin 6, (-1 : ℤ) ^ (k : ℕ) • (u (a k) * (eps5 (a ∘ k.succAbove) : A)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{0, v}.eps5_plucker6 u a

private lemma sumTriplesVal_smul {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (a : A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumTriplesVal (K := K) c ω = sumTriplesVal (fun p q r => a * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_smul a c ω

private lemma sumTriplesVal_sub {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (c₁ c₂ : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumTriplesVal (K := K) c₁ ω - sumTriplesVal c₂ ω =
      sumTriplesVal (fun p q r => c₁ p q r - c₂ p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumTriplesVal_sub c₁ c₂ ω

private lemma sumQuadsVal_smul {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (a : A) (C : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    a • sumQuadsVal (K := K) C ω = sumQuadsVal (fun p q r s => a * C p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_smul a C ω

private lemma sumQuadsVal_sub {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (C₁ C₂ : Fin 5 → Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    sumQuadsVal (K := K) C₁ ω - sumQuadsVal C₂ ω =
      sumQuadsVal (fun p q r s => C₁ p q r s - C₂ p q r s) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.sumQuadsVal_sub C₁ C₂ ω

private lemma oneForm_mul_sumPairsVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumPairsVal (K := K) c ω =
      sumTriplesVal (fun p q r => u p * c q r - u q * c p r + u r * c p q) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumPairsVal u c ω

private lemma oneForm_mul_sumTriplesVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (u : Fin 5 → A) (c : Fin 5 → Fin 5 → Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * sumTriplesVal (K := K) c ω =
      sumQuadsVal (fun p q r s =>
        u p * c q r s - u q * c p r s + u r * c p q s - u s * c p q r) ω :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_sumTriplesVal u c ω

private lemma oneForm_mul_thetaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v u : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvu : ∑ m : Fin 5, v m * u m = 0) (i j : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j =
      u j • phiFormVal v ω i - u i • phiFormVal v ω j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_thetaFormVal hvu i j

private lemma G_smul_phiFormVal_eq {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j : Fin 5) :
    G i • phiFormVal (K := K) v ω j = G j • phiFormVal v ω i :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_phiFormVal_eq hvG hGω i j

private lemma G_smul_oneForm_mul_thetaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) :
    G r • ((∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) * thetaFormVal (K := K) v ω i j) =
      (G i * c j - G j * c i) • phiFormVal v ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.G_smul_oneForm_mul_thetaFormVal hvG hvc hGω i j r

private lemma oneForm_mul_omegaFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0) (i j r : Fin 5) (R gi gj gr : A)
    (hgi : gi * G i = 1) (hgj : gj * G j = 1) (hgr : gr * G r = 1) :
    (∑ s : Fin 5, c s • ExteriorAlgebra.ι A (ω s)) *
        ((-(R * gi * gj)) • thetaFormVal (K := K) v ω i j) =
      (R * c i * gi - R * c j * gj) • (gr • phiFormVal v ω r) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_omegaFormVal hvG hvc hGω i j r R gi gj gr hgi hgj hgr

private lemma oneForm_mul_phiFormVal {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (v u : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (r : Fin 5) :
    (∑ s : Fin 5, u s • ExteriorAlgebra.ι A (ω s)) * phiFormVal (K := K) v ω r =
      u r • vol4EVal v ω - (∑ m : Fin 5, v m * u m) • vol4RVal ω r :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal v u ω r

private lemma vol4EVal_eq_zero_of_unit {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) :
    vol4EVal (K := K) v ω = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.vol4EVal_eq_zero_of_unit hvG hGω r gr hgr

private lemma oneForm_mul_phiFormVal_eq_zero {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc : ∑ m : Fin 5, v m * c m = 0)
    (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (s : Fin 5) :
    (∑ m : Fin 5, c m • ExteriorAlgebra.ι A (ω m)) * phiFormVal (K := K) v ω s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.oneForm_mul_phiFormVal_eq_zero hvG hvc hGω r gr hgr s

private lemma twoForm_mul_thetaFormVal_eq_zero {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    {v G c₁ c₂ : Fin 5 → A} {ω : Fin 5 → KaehlerDifferential K A}
    (hvG : ∑ m : Fin 5, v m * G m = 0) (hvc₁ : ∑ m : Fin 5, v m * c₁ m = 0)
    (hvc₂ : ∑ m : Fin 5, v m * c₂ m = 0) (hGω : ∑ s : Fin 5, G s • ω s = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1) (i j : Fin 5) :
    (∑ m : Fin 5, c₁ m • ExteriorAlgebra.ι A (ω m)) *
      (∑ m : Fin 5, c₂ m • ExteriorAlgebra.ι A (ω m)) *
      thetaFormVal (K := K) v ω i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_ext5_alg.{u, v}.twoForm_mul_thetaFormVal_eq_zero hvG hvc₁ hvc₂ hGω r gr hgr i j

private lemma covDer_mul_covDer_mul_thetaFormVal {K : Type u} [Field K] [CharZero K]
    {A : Type v} [CommRing A] [Algebra K A] {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j =
      dA (K := K) t *
        ((∑ s : Fin 5, wedgeTS (K := K) f4 u4 a x xt xz b y yt yz f4t f4z s •
            dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul_covDer_mul_thetaFormVal
    hvG hGdz r gr hgr f4 u4 a x xt xz b y yt yz f4t f4z hDx hDy hDf4 hx hy hf4 i j

private lemma covDer_mul_covDer_mul_phiFormVal_eq_zero {K : Type u} [Field K] [CharZero K]
    {A : Type v} [CommRing A] [Algebra K A] {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y *
      phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul_covDer_mul_phiFormVal_eq_zero
    hvG hGdz r gr hgr f4 u4 a x xt xz b y yt yz f4t f4z hDx hDy hDf4 hx hy hf4 q

private lemma covDer_mul3_mul_thetaFormVal_eq_zero {K : Type u} [Field K] [CharZero K]
    {A : Type v} [CommRing A] [Algebra K A] {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x xt : A) (xz : Fin 5 → A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDx : KaehlerDifferential.D K A x =
      xt • KaehlerDifferential.D K A t + ∑ s : Fin 5, xz s • KaehlerDifferential.D K A (z s))
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hx : ∑ s : Fin 5, v s * xz s = (a : A) * x)
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (i j : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
      thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) i j = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul3_mul_thetaFormVal_eq_zero
    hvG hGdz r gr hgr f4 u4 a x xt xz b y yt yz c w wt wz f4t f4z hDx hDy hDw hDf4 hx hy hw hf4 i j

private lemma covDer_mul3_mul_phiFormVal_eq_zero {K : Type u} [Field K] [CharZero K]
    {A : Type v} [CommRing A] [Algebra K A] {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f4 : A) (u4 : IsUnit f4)
    (a : ℤ) (x : A)
    (b : ℤ) (y yt : A) (yz : Fin 5 → A)
    (c : ℤ) (w wt : A) (wz : Fin 5 → A) (f4t : A) (f4z : Fin 5 → A)
    (hDy : KaehlerDifferential.D K A y =
      yt • KaehlerDifferential.D K A t + ∑ s : Fin 5, yz s • KaehlerDifferential.D K A (z s))
    (hDw : KaehlerDifferential.D K A w =
      wt • KaehlerDifferential.D K A t + ∑ s : Fin 5, wz s • KaehlerDifferential.D K A (z s))
    (hDf4 : KaehlerDifferential.D K A f4 =
      f4t • KaehlerDifferential.D K A t + ∑ s : Fin 5, f4z s • KaehlerDifferential.D K A (z s))
    (hy : ∑ s : Fin 5, v s * yz s = (b : A) * y)
    (hw : ∑ s : Fin 5, v s * wz s = (c : A) * w)
    (hf4 : ∑ s : Fin 5, v s * f4z s = (4 : A) * f4) (q : Fin 5) :
    covDer (K := K) f4 u4 a x * covDer (K := K) f4 u4 b y * covDer (K := K) f4 u4 c w *
      phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.covDer_mul3_mul_phiFormVal_eq_zero
    hvG hGdz r gr hgr f4 u4 a x b y yt yz c w wt wz f4t f4z hDy hDw hDf4 hy hw hf4 q

private lemma cGysinA_swap01 {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz j i k s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_swap01 f ft fz i j k s

private lemma cGysinA_swap12 {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := K) f ft fz i j k s = -cGysinA (K := K) f ft fz i k j s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_swap12 f ft fz i j k s

private lemma cGysinA_diag01 {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i k s : Fin 5) :
    cGysinA (K := K) f ft fz i i k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_diag01 f ft fz i k s

private lemma cGysinA_euler {K : Type u} [Field K] [CharZero K] {A : Type v} [CommRing A] [Algebra K A]
    {v : Fin 5 → A} (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k) (i j k : Fin 5) :
    ∑ s : Fin 5, v s * cGysinA (K := K) f ft fz i j k s = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindAlg_cov_mul.{u, v}.cGysinA_euler f ft fz heuler i j k

section GysinMulProof

open scoped Classical

variable {K : Type u} [Field K] [CharZero K]
variable {A : Type v} [CommRing A] [Algebra K A]

theorem gysinA_mul_thetaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k a b : Fin 5) :
    (gysinA (K := K) f i j k).1 *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b =
      dA (K := K) t *
        ((∑ s : Fin 5, cGysinA (K := K) f ft fz i j k s • dA (K := K) (z s)) *
          thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Θ := thetaFormVal v Dz a b
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hsmul_sum : ∀ (κ : A) (g : Fin 5 → A),
      κ • (dA (K := K) t * ((∑ s : Fin 5, g s • dA (K := K) (z s)) * Θ)) =
        dA (K := K) t * ((∑ s : Fin 5, (κ * g s) • dA (K := K) (z s)) * Θ) := fun κ g => by
    rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun s _ => by rw [smul_smul]
  have hKsmul_sum : ∀ (c : K) (g : Fin 5 → A),
      c • (dA (K := K) t * ((∑ s : Fin 5, g s • dA (K := K) (z s)) * Θ)) =
        dA (K := K) t * ((∑ s : Fin 5, (c • g s) • dA (K := K) (z s)) * Θ) := fun c g => by
    rw [← Algebra.mul_smul_comm, ← Algebra.smul_mul_assoc, Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun s _ => by
      rw [← algebraMap_smul A c (g s • dA (K := K) (z s)), smul_smul, ← Algebra.smul_def]
  have hraw013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u1 u3, rawA013 (K := K) f' u0 u1 u3 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA013 (K := K) f' ft' fz' u0 u1 u3 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u0 u1 u3
    rw [rawA013, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) a b, hsmul_sum]; rfl
  have hraw023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u2 u3, rawA023 (K := K) f' u0 u2 u3 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA023 (K := K) f' ft' fz' u0 u2 u3 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u0 u2 u3
    rw [rawA023, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) a b, hsmul_sum]; rfl
  have hraw123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u1 u2 u3, rawA123 (K := K) f' u1 u2 u3 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA123 (K := K) f' ft' fz' u1 u2 u3 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u1 u2 u3
    rw [rawA123, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) a b, hsmul_sum]; rfl
  have hraw034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u3 u4, rawA034 (K := K) f' u0 u3 u4 * Θ =
        dA (K := K) t * ((∑ s : Fin 5, rawCA034 (K := K) f' ft' fz' u0 u3 u4 s • dA (K := K) (z s)) * Θ) := by
    intro f' ft' fz' hD' he' u0 u3 u4
    unfold rawA034 rawCA034
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      sub_mul, add_mul, mul_sub, mul_add]
    congr 1
    · congr 1
      · rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0)
            4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 0) (hD' 3) (hD' 4)
            (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4) a b, hsmul_sum, hKsmul_sum]
      · rw [Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
            4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 1) (hD' 3) (hD' 4)
            (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3)
            (by simpa [gysinWt] using he' 4) a b, hsmul_sum]
    · rw [Algebra.smul_mul_assoc,
        covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
          3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) (hD' 1) (hD' 5) (hD' 4)
          (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 5)
          (by simpa [gysinWt] using he' 4) a b, hsmul_sum]
  have hord : ∀ p q w : Fin 5, (gysinAOrd (K := K) f p q w).1 * Θ =
      dA (K := K) t * ((∑ s : Fin 5, cGysinAOrd (K := K) f ft fz p q w s • dA (K := K) (z s)) * Θ) := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ ⟨w, hw⟩
    unfold gysinAOrd cGysinAOrd
    dsimp only
    split
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 3)
      · simp only [dif_pos h]; exact hraw013 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · simp only [dif_pos h]; exact hraw023 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 3)
      · simp only [dif_pos h]; exact hraw123 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA124, rawCA124, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw013 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 1) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA014, rawCA014, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw123 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 2) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA024, rawCA024, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw023 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 1) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · simp only [dif_pos h]
        change rawA134 (K := K) f h.1 h.2.1 h.2.2 * Θ = _
        rw [rawA134, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_thetaFormVal hvG hGdz r gr hgr (f 4) h.2.2
            3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4)
            (hDf 1) (hDf 3) (hDf 4)
            (by simpa [gysinWt] using heuler 1) (by simpa [gysinWt] using heuler 3)
            (by simpa [gysinWt] using heuler 4) a b, hsmul_sum, hKsmul_sum]; rfl
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 0) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · simp only [dif_pos h]; exact hraw034 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · by_cases h : IsUnit (f 2) ∧ IsUnit (f 3) ∧ IsUnit (f 4)
      · simp only [h, and_self, ↓reduceDIte, rawA234, rawCA234, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
        exact congrArg Neg.neg (hraw034 _ _ _ hDf_swap heul_swap h.1 h.2.2 h.2.1)
      · simp only [h, ↓reduceDIte, Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
    · simp only [Submodule.coe_zero, zero_mul, zero_smul, Finset.sum_const_zero, mul_zero]
  unfold gysinA cGysinA
  split_ifs
  · exact hord i j k
  · simp only [Submodule.coe_neg, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
    exact congrArg Neg.neg (hord i k j)
  · simp only [Submodule.coe_neg, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
    exact congrArg Neg.neg (hord j i k)
  · exact hord j k i
  · exact hord k i j
  · simp only [Submodule.coe_neg, neg_smul, Finset.sum_neg_distrib, neg_mul, mul_neg]
    exact congrArg Neg.neg (hord k j i)
  · simp

/-- **Master Wedge Theorem II (`gysinA ∧ ω_{ab} = dt ∧ (R c_a g_a - R c_b g_b) (g_r Φ_r)`):** -/
theorem gysinA_mul_omegaFormVal {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k a b r : Fin 5) (R ga gb gr : A)
    (hga : ga * G a = 1) (hgb : gb * G b = 1) (hgr : gr * G r = 1) :
    (gysinA (K := K) f i j k).1 *
        ((-(R * ga * gb)) • thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b) =
      dA (K := K) t *
        ((R * cGysinA (K := K) f ft fz i j k a * ga -
          R * cGysinA (K := K) f ft fz i j k b * gb) •
          (gr • phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) r)) := by
  rw [Algebra.mul_smul_comm, gysinA_mul_thetaFormVal hvG hGdz r gr hgr f ft fz hDf heuler i j k a b,
    ← Algebra.mul_smul_comm, ← Algebra.mul_smul_comm]
  congr 1
  exact oneForm_mul_omegaFormVal hvG (cGysinA_euler f ft fz heuler i j k) hGdz a b r R ga gb gr
    hga hgb hgr

/-- **Master Vanishing Theorem I (`gysinA ∧ Φ_q = 0`):** -/
theorem gysinA_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j k q : Fin 5) :
    (gysinA (K := K) f i j k).1 *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Φ := phiFormVal v Dz q
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have h013 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u1 u3, rawA013 (K := K) f' u0 u1 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u0 u1 u3
    rw [rawA013, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) q, smul_zero]
  have h023 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u2 u3, rawA023 (K := K) f' u0 u2 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u0 u2 u3
    rw [rawA023, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) q, smul_zero]
  have h123 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u1 u2 u3, rawA123 (K := K) f' u1 u2 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u1 u2 u3
    rw [rawA123, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3 2 (f' 0) (ft' 0) (fz' 0)
        3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 1)
        (by simpa [gysinWt] using he' 3) q, smul_zero]
  have h034 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u0 u3 u4, rawA034 (K := K) f' u0 u3 u4 * Φ = 0 := by
    intro f' ft' fz' hD' he' u0 u3 u4
    rw [rawA034, sub_mul, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 4) u4 2 (f' 0) (ft' 0) (fz' 0)
        4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 0) (hD' 3) (hD' 4)
        (by simpa [gysinWt] using he' 0) (by simpa [gysinWt] using he' 3)
        (by simpa [gysinWt] using he' 4) q,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
        4 (f' 3) (ft' 3) (fz' 3) (ft' 4) (fz' 4) (hD' 1) (hD' 3) (hD' 4)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3)
        (by simpa [gysinWt] using he' 4) q,
      covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 4) u4 3 (f' 1) (ft' 1) (fz' 1)
        3 (f' 5) (ft' 5) (fz' 5) (ft' 4) (fz' 4) (hD' 1) (hD' 5) (hD' 4)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 5)
        (by simpa [gysinWt] using he' 4) q]
    simp
  have hord : ∀ p w m : Fin 5, (gysinAOrd (K := K) f p w m).1 * Φ = 0 := by
    intro p w m
    unfold gysinAOrd
    split
    · split_ifs with h
      · exact h013 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h023 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · exact h123 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · change rawA124 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA124, neg_mul, h013 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2, neg_zero]
      · simp
    · split_ifs with h
      · change rawA014 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA014, neg_mul, h123 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2, neg_zero]
      · simp
    · split_ifs with h
      · change rawA024 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA024, neg_mul, h023 _ _ _ hDf_swap heul_swap h.2.1 h.1 h.2.2, neg_zero]
      · simp
    · split_ifs with h
      · change rawA134 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA134, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
          covDer_mul_covDer_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f 4) h.2.2
            3 (f 1) (ft 1) (fz 1) 4 (f 3) (ft 3) (fz 3) (ft 4) (fz 4)
            (hDf 1) (hDf 3) (hDf 4)
            (by simpa [gysinWt] using heuler 1) (by simpa [gysinWt] using heuler 3)
            (by simpa [gysinWt] using heuler 4) q, smul_zero, smul_zero]
      · simp
    · split_ifs with h
      · exact h034 f ft fz hDf heuler h.1 h.2.1 h.2.2
      · simp
    · split_ifs with h
      · change rawA234 (K := K) f h.1 h.2.1 h.2.2 * Φ = 0
        rw [rawA234, neg_mul, h034 _ _ _ hDf_swap heul_swap h.1 h.2.2 h.2.1, neg_zero]
      · simp
    · simp
  unfold gysinA
  split_ifs
  · exact hord i j k
  · rw [Submodule.coe_neg, neg_mul, hord i k j, neg_zero]
  · rw [Submodule.coe_neg, neg_mul, hord j i k, neg_zero]
  · exact hord j k i
  · exact hord k i j
  · rw [Submodule.coe_neg, neg_mul, hord k j i, neg_zero]
  · simp

/-- **Master Vanishing Theorem II (`gysinB ∧ Θ_{ab} = 0`):** -/
theorem gysinB_mul_thetaFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j a b : Fin 5) :
    (gysinB (K := K) f i j).1 *
        thetaFormVal v (fun s => KaehlerDifferential.D K A (z s)) a b = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Θ := thetaFormVal v Dz a b
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hB23 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u2 u3, rawB23 (K := K) f' u2 u3 * Θ = 0 := by
    intro f' ft' fz' hD' he' u2 u3
    rw [rawB23, Algebra.smul_mul_assoc, sub_mul, sub_mul, sub_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      covDer_mul3_mul_thetaFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        3 (f' 5) (ft' 5) (fz' 5) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 5) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 5) (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) a b,
      covDer_mul3_mul_thetaFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        4 (f' 4) (ft' 4) (fz' 4) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 4) (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 4) (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) a b]
    simp
  unfold gysinB
  split
  · split_ifs with h
    · exact hB23 f ft fz hDf heuler h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB23 (K := K) f h.1 h.2) * Θ = 0
      rw [neg_mul, hB23 f ft fz hDf heuler h.1 h.2, neg_zero]
    · simp
  · split_ifs with h
    · change rawB04 (K := K) f h.1 h.2 * Θ = 0
      rw [rawB04]; exact hB23 _ _ _ hDf_swap heul_swap h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB04 (K := K) f h.1 h.2) * Θ = 0
      rw [rawB04, neg_mul, hB23 _ _ _ hDf_swap heul_swap h.1 h.2, neg_zero]
    · simp
  · simp

/-- **Master Vanishing Theorem III (`gysinB ∧ Φ_q = 0`):** -/
theorem gysinB_mul_phiFormVal_eq_zero {v G : Fin 5 → A} {t : A} {z : Fin 5 → A}
    (hvG : ∑ m : Fin 5, v m * G m = 0)
    (hGdz : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (r : Fin 5) (gr : A) (hgr : gr * G r = 1)
    (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A)
    (hDf : ∀ k : Fin 6, KaehlerDifferential.D K A (f k) =
      ft k • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz k s • KaehlerDifferential.D K A (z s))
    (heuler : ∀ k : Fin 6, ∑ s : Fin 5, v s * fz k s = (gysinWt k : A) * f k)
    (i j q : Fin 5) :
    (gysinB (K := K) f i j).1 *
        phiFormVal v (fun s => KaehlerDifferential.D K A (z s)) q = 0 := by
  let Dz := fun s : Fin 5 => KaehlerDifferential.D K A (z s)
  let Φ := phiFormVal v Dz q
  have hDf_swap : ∀ m : Fin 6, KaehlerDifferential.D K A (swapF f m) =
      swapF ft m • KaehlerDifferential.D K A t +
        ∑ s : Fin 5, swapF fz m s • KaehlerDifferential.D K A (z s) := by
    intro m; fin_cases m <;> exact hDf _
  have heul_swap : ∀ m : Fin 6, ∑ s : Fin 5, v s * swapF fz m s = (gysinWt m : A) * swapF f m := by
    intro m; fin_cases m
    · exact heuler 2
    · exact heuler 1
    · exact heuler 0
    · exact heuler 4
    · exact heuler 3
    · exact heuler 5
  have hB23 : ∀ (f' ft' : Fin 6 → A) (fz' : Fin 6 → Fin 5 → A),
      (∀ m : Fin 6, KaehlerDifferential.D K A (f' m) =
        ft' m • KaehlerDifferential.D K A t + ∑ s : Fin 5, fz' m s • Dz s) →
      (∀ m : Fin 6, ∑ s : Fin 5, v s * fz' m s = (gysinWt m : A) * f' m) →
      ∀ u2 u3, rawB23 (K := K) f' u2 u3 * Φ = 0 := by
    intro f' ft' fz' hD' he' u2 u3
    rw [rawB23, Algebra.smul_mul_assoc, sub_mul, sub_mul, sub_mul,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
      covDer_mul3_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        3 (f' 5) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) q,
      covDer_mul3_mul_phiFormVal_eq_zero hvG hGdz r gr hgr (f' 3) u3
        4 (f' 4) 2 (f' 0) (ft' 0) (fz' 0) 3 (f' 1) (ft' 1) (fz' 1) (ft' 3) (fz' 3)
        (hD' 0) (hD' 1) (hD' 3)
        (by simpa [gysinWt] using he' 0)
        (by simpa [gysinWt] using he' 1) (by simpa [gysinWt] using he' 3) q]
    simp
  unfold gysinB
  split
  · split_ifs with h
    · exact hB23 f ft fz hDf heuler h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB23 (K := K) f h.1 h.2) * Φ = 0
      rw [neg_mul, hB23 f ft fz hDf heuler h.1 h.2, neg_zero]
    · simp
  · split_ifs with h
    · change rawB04 (K := K) f h.1 h.2 * Φ = 0
      rw [rawB04]; exact hB23 _ _ _ hDf_swap heul_swap h.1 h.2
    · simp
  · split_ifs with h
    · change -(rawB04 (K := K) f h.1 h.2) * Φ = 0
      rw [rawB04, neg_mul, hB23 _ _ _ hDf_swap heul_swap h.1 h.2, neg_zero]
    · simp
  · simp

end GysinMulProof

end FptGysinBindAlg

end

universe u v

theorem solution : FptGysinBindAlg.GysinBindAlgGysinMulBundle.{u, v} where
  gysinA_mul_thetaFormVal := FptGysinBindAlg.gysinA_mul_thetaFormVal
  gysinA_mul_omegaFormVal := FptGysinBindAlg.gysinA_mul_omegaFormVal
  gysinA_mul_phiFormVal_eq_zero := FptGysinBindAlg.gysinA_mul_phiFormVal_eq_zero
  gysinB_mul_thetaFormVal_eq_zero := FptGysinBindAlg.gysinB_mul_thetaFormVal_eq_zero
  gysinB_mul_phiFormVal_eq_zero := FptGysinBindAlg.gysinB_mul_phiFormVal_eq_zero
