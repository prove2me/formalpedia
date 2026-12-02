-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechOmegaLift_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:23:46.187035+00:00
-- url     : https://prove2.me/submissions/4b154a9d-f5a5-4171-ac4e-5c73c9a314fc

import Definitions.hex_b1.hex_10.Def_HodgeComputerFPT_CechOmegaLift_Cocycle

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCechOmegaLift

section CocycleProof

open FptNormContactMap

section SmoothThreefoldProof

variable {K : Type} [CommRing K]
variable {H : MvPolynomial (Fin 4) K} (hH : H.IsHomogeneous 6)

section CocycleSec

variable {P4 : MvPolynomial (Fin 4) K} (hP4 : P4.IsHomogeneous 4)

lemma dGSec_symm (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i s : Fin 5) :
    dGSec hH k hU i s = dGSec hH k hU s i := by
  unfold dGSec
  have hdeg : 6 - wt5 i - wt5 s = 6 - wt5 s - wt5 i := by omega
  exact secOf_congr_deg hH k hU hdeg (G_deriv_symm H i s) _ _

lemma RSec_eq_aeval_mul (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    RSec hH hP4 k hU =
      MvPolynomial.aeval (fun j : Fin 4 => zSec hH k hU j.castSucc) P4 * zSec hH k hU 4 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [← secOf_ofBase_eq_aeval hH k hU P4 hP4]
  have hmul := secOf_mul hH k hU
    (show CyclicGradRing.ofBase (H := H) P4 ∈ CyclicGradRing.grade K H 4 from
      ⟨hP4, by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
    (Z_hom_mem H 4)
  exact hmul

lemma dRSec_castSucc (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (j : Fin 4) :
    dRSec hH hP4 k hU j.castSucc =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) (MvPolynomial.pderiv j P4) *
        zSec hH k hU 4 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  rw [← secOf_ofBase_eq_aeval hH k hU (MvPolynomial.pderiv j P4) (mv_pderiv_isHomogeneous hP4 j)]
  have hmul := secOf_mul hH k hU
    (show CyclicGradRing.ofBase (H := H) (MvPolynomial.pderiv j P4) ∈ CyclicGradRing.grade K H 3 from
      ⟨mv_pderiv_isHomogeneous hP4 j,
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero],
        by split_ifs <;> simp [CyclicGradRing.ofBase, MvPolynomial.isHomogeneous_zero]⟩)
    (Z_hom_mem H 4)
  unfold dRSec
  have hdeg : 6 - wt5 j.castSucc = 3 + wt5 4 := by fin_cases j <;> decide
  exact (secOf_congr_deg hH k hU hdeg (R_deriv_castSucc H P4 j) _ _).trans hmul

lemma dRSec_last (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    dRSec hH hP4 k hU 4 =
      MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc) P4 := by
  rw [← secOf_ofBase_eq_aeval hH k hU P4 hP4]
  unfold dRSec
  exact secOf_congr hH k hU (R_deriv_last H P4) _ _

theorem kaehler_D_RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (RSec hH hP4 k hU) =
      ∑ s : Fin 5, dRSec hH hP4 k hU s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) := by
  rw [RSec_eq_aeval_mul, Derivation.leibniz, kaehler_D_aeval, Finset.smul_sum, Fin.sum_univ_five,
    Fin.sum_univ_four]
  change _ = dRSec hH hP4 k hU (0 : Fin 4).castSucc • _ + dRSec hH hP4 k hU (1 : Fin 4).castSucc • _ +
      dRSec hH hP4 k hU (2 : Fin 4).castSucc • _ + dRSec hH hP4 k hU (3 : Fin 4).castSucc • _ +
      dRSec hH hP4 k hU 4 • _
  simp only [dRSec_castSucc, dRSec_last, smul_smul, mul_comm (zSec hH k hU 4)]
  abel

theorem kaehler_D_GSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    KaehlerDifferential.D K (Sec (sTH hH) U) (GSec hH k hU i) =
      ∑ s : Fin 5, dGSec hH k hU i s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hU s) := by
  by_cases hi : i.val < 4
  · let i' : Fin 4 := ⟨i.val, hi⟩
    have hi_eq : i = i'.castSucc := Fin.ext rfl
    rw [hi_eq, GSec_castSucc, kaehler_D_aeval, Fin.sum_univ_five, Fin.sum_univ_four]
    have h4 : dGSec hH k hU i'.castSucc 4 = 0 := by
      unfold dGSec
      have hz : G_deriv H i'.castSucc 4 = 0 := by simp [G_deriv, i'.isLt]
      exact (secOf_congr hH k hU hz _ (zero_mem _)).trans (secOf_zero hH k hU _)
    have hcs : ∀ j : Fin 4, dGSec hH k hU i'.castSucc j.castSucc =
        MvPolynomial.aeval (fun s : Fin 4 => zSec hH k hU s.castSucc)
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i' H)) := fun j => by
      rw [← secOf_ofBase_eq_aeval hH k hU _ (mv_pderiv_isHomogeneous (mv_pderiv_isHomogeneous hH i') j)]
      unfold dGSec
      have hwt_cs : ∀ t : Fin 4, wt5 t.castSucc = 1 := by decide
      have hdeg : 6 - wt5 i'.castSucc - wt5 j.castSucc = 4 := by
        rw [hwt_cs i', hwt_cs j]
      have heq : G_deriv H i'.castSucc j.castSucc =
          CyclicGradRing.ofBase (MvPolynomial.pderiv j (MvPolynomial.pderiv i' H)) := by
        simp [G_deriv, i'.isLt, j.isLt]
      exact secOf_congr_deg hH k hU hdeg heq _ _
    change _ = dGSec hH k hU i'.castSucc (0 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc (1 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc (2 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc (3 : Fin 4).castSucc • _ +
        dGSec hH k hU i'.castSucc 4 • _
    rw [h4, zero_smul, add_zero, hcs 0, hcs 1, hcs 2, hcs 3]
    rfl
  · have hi4 : i = 4 := Fin.ext (by omega)
    subst hi4
    rw [GSec_last, (KaehlerDifferential.D K (Sec (sTH hH) U)).map_smul, kaehler_D_pow, Fin.sum_univ_five]
    have hz : ∀ j : Fin 4, dGSec hH k hU 4 j.castSucc = 0 := fun j => by
      unfold dGSec
      have hne : j.castSucc ≠ 4 := Fin.castSucc_ne_last j
      have h0 : G_deriv H 4 j.castSucc = 0 := by simp [G_deriv, hne]
      exact (secOf_congr hH k hU h0 _ (zero_mem _)).trans (secOf_zero hH k hU _)
    have h4 : dGSec hH k hU 4 4 = (6 : K) • zSec hH k hU 4 := by
      let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
      unfold dGSec zSec
      have hdeg : 6 - wt5 (4 : Fin 5) - wt5 (4 : Fin 5) = wt5 (4 : Fin 5) := by decide
      have heq : G_deriv H 4 4 = (6 : K) • Z_hom H 4 := by simp [G_deriv, Z_hom_last]
      exact (secOf_congr_deg hH k hU hdeg heq _ ((CyclicGradRing.grade K H _).smul_mem 6 (Z_hom_mem H 4))).trans
        (secOf_smul hH k hU (6 : K) (Z_hom_mem H 4))
    change _ = dGSec hH k hU 4 (0 : Fin 4).castSucc • _ + dGSec hH k hU 4 (1 : Fin 4).castSucc • _ +
        dGSec hH k hU 4 (2 : Fin 4).castSucc • _ + dGSec hH k hU 4 (3 : Fin 4).castSucc • _ +
        dGSec hH k hU 4 4 • _
    have hcoeff : (3 : K) • (((2 : ℕ) : Sec (sTH hH) U) * zSec hH k hU 4) = (6 : K) • zSec hH k hU 4 := by
      rw [Nat.cast_ofNat, Algebra.smul_def, Algebra.smul_def, map_ofNat, map_ofNat]; ring
    rw [hz 0, hz 1, hz 2, hz 3, h4, zero_smul, zero_smul, zero_smul, zero_smul,
      zero_add, zero_add, zero_add, zero_add, show (2 : ℕ) - 1 = 1 by decide, pow_one,
      ← IsScalarTower.smul_assoc, hcoeff]

theorem euler_RSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dRSec hH hP4 k hU s =
      (6 : Sec (sTH hH) U) * RSec hH hP4 k hU := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hprod_mem : ∀ s : Fin 5, Z_hom H s * R_deriv H P4 s ∈ CyclicGradRing.grade K H 6 := fun s => by
    have h1 := SetLike.mul_mem_graded (Z_hom_mem H s) (R_deriv_mem H hP4 s)
    have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
    rwa [hsum] at h1
  have hmem : ∀ s : Fin 5,
      ((wt5 s : ℕ) : K) • (Z_hom H s * R_deriv H P4 s) ∈ CyclicGradRing.grade K H 6 := fun s =>
    (CyclicGradRing.grade K H 6).smul_mem _ (hprod_mem s)
  have h6 := secOf_congr hH k hU (euler_R_hom H hP4) (sum_mem fun s _ => hmem s)
    ((CyclicGradRing.grade K H 6).smul_mem (6 : K) (R_hom_mem H hP4))
  rw [secOf_sum (hf := hmem), secOf_smul hH k hU (6 : K) (R_hom_mem H hP4), Algebra.smul_def, map_ofNat] at h6
  change _ = (6 : Sec (sTH hH) U) * secOf hH k hU (R_hom H P4) (R_hom_mem H hP4)
  rw [← h6]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [secOf_smul hH k hU ((wt5 s : ℕ) : K) (hprod_mem s)]
  have hsum : wt5 s + (6 - wt5 s) = 6 := by have := wt5_le_two s; omega
  have hmul : secOf hH k hU (Z_hom H s * R_deriv H P4 s) (hprod_mem s) =
      zSec hH k hU s * dRSec hH hP4 k hU s :=
    (secOf_congr_deg hH k hU hsum.symm rfl (hprod_mem s)
      (SetLike.mul_mem_graded (Z_hom_mem H s) (R_deriv_mem H hP4 s))).trans
      (secOf_mul hH k hU (Z_hom_mem H s) (R_deriv_mem H hP4 s))
  rw [hmul, Algebra.smul_def, map_natCast, mul_assoc]

theorem euler_dGSec (k : Fin 4) {U : (THScheme hH).Opens}
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) (i : Fin 5) :
    ∑ s : Fin 5, (wt5 s : Sec (sTH hH) U) * zSec hH k hU s * dGSec hH k hU i s =
      ((6 - wt5 i : ℕ) : Sec (sTH hH) U) * GSec hH k hU i := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  have hprod_mem : ∀ s : Fin 5, Z_hom H s * G_deriv H i s ∈ CyclicGradRing.grade K H (6 - wt5 i) := fun s => by
    have h1 := SetLike.mul_mem_graded (Z_hom_mem H s) (G_deriv_mem hH i s)
    have hsum : wt5 s + (6 - wt5 i - wt5 s) = 6 - wt5 i := by
      have := wt5_le_two i; have := wt5_le_two s; omega
    rwa [hsum] at h1
  have hmem : ∀ s : Fin 5,
      ((wt5 s : ℕ) : K) • (Z_hom H s * G_deriv H i s) ∈ CyclicGradRing.grade K H (6 - wt5 i) := fun s =>
    (CyclicGradRing.grade K H (6 - wt5 i)).smul_mem _ (hprod_mem s)
  have hE := secOf_congr hH k hU (euler_G_deriv hH i) (sum_mem fun s _ => hmem s)
    ((CyclicGradRing.grade K H (6 - wt5 i)).smul_mem _ (G_hom_mem hH i))
  rw [secOf_sum (hf := hmem), secOf_smul hH k hU ((6 - wt5 i : ℕ) : K) (G_hom_mem hH i), Algebra.smul_def, map_natCast] at hE
  change _ = ((6 - wt5 i : ℕ) : Sec (sTH hH) U) * secOf hH k hU (G_hom H i) (G_hom_mem hH i)
  rw [← hE]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [secOf_smul hH k hU ((wt5 s : ℕ) : K) (hprod_mem s)]
  have hsum : wt5 s + (6 - wt5 i - wt5 s) = 6 - wt5 i := by
    have := wt5_le_two i; have := wt5_le_two s; omega
  have hmul : secOf hH k hU (Z_hom H s * G_deriv H i s) (hprod_mem s) =
      zSec hH k hU s * dGSec hH k hU i s :=
    (secOf_congr_deg hH k hU hsum.symm rfl (hprod_mem s)
      (SetLike.mul_mem_graded (Z_hom_mem H s) (G_deriv_mem hH i s))).trans
      (secOf_mul hH k hU (Z_hom_mem H s) (G_deriv_mem hH i s))
  rw [hmul, Algebra.smul_def, map_natCast, mul_assoc]

lemma tauSec_res (i : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hU : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc)) :
    deRhamSecRes (sTH hH) hVU 3 (tauSec hH hP4 i k hU) = tauSec hH hP4 i k (hVU.trans hU) := by
  unfold tauSec
  rw [deRhamSecRes, deRhamMap_smul, deRhamMap_PhiForm]
  have hres_z : (secRes (sTH hH) hVU) ∘ zSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) =
      zSec hH k ((hVU.trans hU).trans (basicOpen_gk_le_Z hH i k)) :=
    funext fun s => zSec_res hH k hVU _ s
  have hres_Dz : (kaehlerMap (secRes (sTH hH) hVU)) ∘
      (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k (hU.trans (basicOpen_gk_le_Z hH i k)) s)) =
      fun s => KaehlerDifferential.D K (Sec (sTH hH) V) (zSec hH k ((hVU.trans hU).trans (basicOpen_gk_le_Z hH i k)) s) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, zSec_res]
  rw [hres_z, hres_Dz]
  congr 1

lemma omegaSec_res (i j : Fin 5) (k : Fin 4) {U V : (THScheme hH).Opens} (hVU : V ≤ U)
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamSecRes (sTH hH) hVU 2 (omegaSec hH hP4 i j k hUi hUj) =
      omegaSec hH hP4 i j k (hVU.trans hUi) (hVU.trans hUj) := by
  unfold omegaSec
  rw [deRhamSecRes, deRhamMap_smul, deRhamMap_ThetaForm]
  have hres_z : (secRes (sTH hH) hVU) ∘ zSec hH k (hUi.trans (basicOpen_gk_le_Z hH i k)) =
      zSec hH k ((hVU.trans hUi).trans (basicOpen_gk_le_Z hH i k)) :=
    funext fun s => zSec_res hH k hVU _ s
  have hres_Dz : (kaehlerMap (secRes (sTH hH) hVU)) ∘
      (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k (hUi.trans (basicOpen_gk_le_Z hH i k)) s)) =
      fun s => KaehlerDifferential.D K (Sec (sTH hH) V) (zSec hH k ((hVU.trans hUi).trans (basicOpen_gk_le_Z hH i k)) s) :=
    funext fun s => by simp only [Function.comp_apply, kaehlerMap_D, zSec_res]
  rw [hres_z, hres_Dz]
  congr 1

/-- Helper: chart change of `GInvSec i k` vs `GInvSec i l`:
`GInvSec i k = λ^{6 - w_i} * GInvSec i l` where `λ = x_k / x_l`. -/
lemma GInvSec_chart_change (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)) :
    GInvSec hH i k hUk =
      (secOf hH l (hUl.trans (basicOpen_gk_le_Z hH i l)) (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)) ^ (6 - wt5 i) *
        GInvSec hH i l hUl := by
  let hUZk := hUk.trans (basicOpen_gk_le_Z hH i k)
  let hUZl := hUl.trans (basicOpen_gk_le_Z hH i l)
  let lam := secOf hH l hUZl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
  have hG : GSec hH l hUZl i = lam ^ (6 - wt5 i) * GSec hH k hUZk i :=
    secOf_chart_change hH k l hUZk hUZl (G_hom H i) (G_hom_mem hH i)
  calc
    GInvSec hH i k hUk
      = GInvSec hH i k hUk * (GSec hH l hUZl i * GInvSec hH i l hUl) := by
          rw [GSec_mul_GInvSec hH i l hUl, mul_one]
    _ = GInvSec hH i k hUk * (lam ^ (6 - wt5 i) * GSec hH k hUZk i * GInvSec hH i l hUl) := by
          rw [hG]
    _ = (GInvSec hH i k hUk * GSec hH k hUZk i) * (lam ^ (6 - wt5 i) * GInvSec hH i l hUl) := by
          ring
    _ = lam ^ (6 - wt5 i) * GInvSec hH i l hUl := by
          rw [GInvSec_mul_GSec hH i k hUk, one_mul]

/-- Helper: chart change of `D(zSec l s)` in terms of `D(zSec k s)` and `D(lam)`. -/
private lemma DzSec_chart_change (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H l.castSucc)) (s : Fin 5) :
    let lam := secOf hH l hUl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
    KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUl s) =
      lam ^ wt5 s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUk s) +
        ((wt5 s : Sec (sTH hH) U) * zSec hH k hUk s * lam ^ (wt5 s - 1)) •
          KaehlerDifferential.D K (Sec (sTH hH) U) lam := by
  intro lam
  have hz : zSec hH l hUl s = lam ^ wt5 s * zSec hH k hUk s :=
    secOf_chart_change hH k l hUk hUl (Z_hom H s) (Z_hom_mem H s)
  rw [hz, Derivation.leibniz, kaehler_D_pow, smul_smul]
  congr 1
  congr 1; ring

/-- Chart-change invariance of `tauSec` via **(L1a)**! -/
theorem tauSec_chart_change (i : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc)) :
    tauSec hH hP4 i l hUl = tauSec hH hP4 i k hUk := by
  let hUZk := hUk.trans (basicOpen_gk_le_Z hH i k)
  let hUZl := hUl.trans (basicOpen_gk_le_Z hH i l)
  let lam := secOf hH l hUZl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
  have hPhi : PhiForm (zSec hH l hUZl)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) i =
      lam ^ (6 - wt5 i) • PhiForm (zSec hH k hUZk)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s)) i := by
    have hz : zSec hH l hUZl = fun s => lam ^ wt5 s * zSec hH k hUZk s :=
      funext fun s => secOf_chart_change hH k l hUZk hUZl (Z_hom H s) (Z_hom_mem H s)
    have hDz : (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) =
        fun s => lam ^ wt5 s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s) +
          ((wt5 s : Sec (sTH hH) U) * zSec hH k hUZk s * lam ^ (wt5 s - 1)) •
            KaehlerDifferential.D K (Sec (sTH hH) U) lam :=
      funext fun s => DzSec_chart_change hH k l hUZk hUZl s
    rw [hDz, hz]
    exact PhiForm_scale _ _ lam _ i
  have hR : RSec hH hP4 l hUZl = lam ^ 6 * RSec hH hP4 k hUZk :=
    secOf_chart_change hH k l hUZk hUZl (R_hom H P4) (R_hom_mem H hP4)
  have hdR : dRSec hH hP4 l hUZl i = lam ^ (6 - wt5 i) * dRSec hH hP4 k hUZk i :=
    secOf_chart_change hH k l hUZk hUZl (R_deriv H P4 i) (R_deriv_mem H hP4 i)
  have hdG : dGSec hH l hUZl i i = lam ^ (6 - wt5 i - wt5 i) * dGSec hH k hUZk i i :=
    secOf_chart_change hH k l hUZk hUZl (G_deriv H i i) (G_deriv_mem hH i i)
  have hGi := GInvSec_chart_change hH i k l hUk hUl
  -- Note `lam` is invertible on `U`, and in fact ALL powers of `lam` group into `(lam^{6-w_i} * GInv_l)^n = GInv_k^n`!
  unfold tauSec
  dsimp only
  rw [hPhi, smul_smul, hR, hdR, hdG, hGi]
  congr 1
  have hwi := wt5_le_two i
  have hexp : 6 + (6 - wt5 i - wt5 i) + (6 - wt5 i) = 3 * (6 - wt5 i) := by omega
  have h1 : lam ^ 6 * lam ^ (6 - wt5 i - wt5 i) * lam ^ (6 - wt5 i) = (lam ^ (6 - wt5 i)) ^ 3 := by
    rw [← pow_add, ← pow_add, hexp, ← pow_mul, mul_comm]
  linear_combination (RSec hH hP4 k hUZk * dGSec hH k hUZk i i * GInvSec hH i l hUl ^ 3) * h1

/-- Chart-change invariance of `omegaSec` via **(L1b)**! -/
theorem omegaSec_chart_change (i j : Fin 5) (k l : Fin 4) {U : (THScheme hH).Opens}
    (hUik : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUjk : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUil : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H l.castSucc))
    (hUjl : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H l.castSucc)) :
    omegaSec hH hP4 i j l hUil hUjl = omegaSec hH hP4 i j k hUik hUjk := by
  let hUZk := hUik.trans (basicOpen_gk_le_Z hH i k)
  let hUZl := hUil.trans (basicOpen_gk_le_Z hH i l)
  let lam := secOf hH l hUZl (Z_hom H k.castSucc) (Z_hom_mem H k.castSucc)
  have hTheta : ThetaForm (zSec hH l hUZl)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) i j =
      lam ^ (6 - wt5 i - wt5 j) • ThetaForm (zSec hH k hUZk)
        (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s)) i j := by
    have hz : zSec hH l hUZl = fun s => lam ^ wt5 s * zSec hH k hUZk s :=
      funext fun s => secOf_chart_change hH k l hUZk hUZl (Z_hom H s) (Z_hom_mem H s)
    have hDz : (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH l hUZl s)) =
        fun s => lam ^ wt5 s • KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZk s) +
          ((wt5 s : Sec (sTH hH) U) * zSec hH k hUZk s * lam ^ (wt5 s - 1)) •
            KaehlerDifferential.D K (Sec (sTH hH) U) lam :=
      funext fun s => DzSec_chart_change hH k l hUZk hUZl s
    rw [hDz, hz]
    exact ThetaForm_scale _ _ lam _ i j
  have hR : RSec hH hP4 l hUZl = lam ^ 6 * RSec hH hP4 k hUZk :=
    secOf_chart_change hH k l hUZk hUZl (R_hom H P4) (R_hom_mem H hP4)
  have hGi := GInvSec_chart_change hH i k l hUik hUil
  have hGj := GInvSec_chart_change hH j k l hUjk hUjl
  unfold omegaSec
  dsimp only
  rw [hTheta, smul_smul, hR, hGi, hGj]
  congr 1
  have hwi := wt5_le_two i; have hwj := wt5_le_two j
  have hexp : 6 + (6 - wt5 i - wt5 j) = (6 - wt5 i) + (6 - wt5 j) := by omega
  have h1 : lam ^ 6 * lam ^ (6 - wt5 i - wt5 j) = lam ^ (6 - wt5 i) * lam ^ (6 - wt5 j) := by
    rw [← pow_add, hexp, pow_add]
  linear_combination -(RSec hH hP4 k hUZk * GInvSec hH i l hUil * GInvSec hH j l hUjl) * h1

private lemma omega_cocycle_alg {A : Type*} [CommRing A] [Algebra K A]
    {z G : Fin 5 → A} (heuler : ∑ s : Fin 5, (wt5 s : A) * z s * G s = 0)
    (hd : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (i j r : Fin 5) (R gi gj gr : A)
    (hi : gi * G i = 1) (hj : gj * G j = 1) (hr : gr * G r = 1) :
    (-(R * gj * gr)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) j r +
    -((-(R * gi * gr)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i r) +
    (-(R * gi * gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j = 0 := by
  have hcoc := ThetaForm_cocycle (K := K) heuler hd i j r
  have hscaled := congrArg (fun x => (-(R * gi * gj * gr)) • x) hcoc
  rw [smul_zero, smul_add, smul_sub, smul_smul, smul_smul, smul_smul] at hscaled
  have hmul_i : -(R * gi * gj * gr) * G i = -(R * gj * gr) := by
    linear_combination -(R * gj * gr) * hi
  have hmul_j : -(R * gi * gj * gr) * G j = -(R * gi * gr) := by
    linear_combination -(R * gi * gr) * hj
  have hmul_r : -(R * gi * gj * gr) * G r = -(R * gi * gj) := by
    linear_combination -(R * gi * gj) * hr
  rw [hmul_i, hmul_j, hmul_r] at hscaled
  rwa [← sub_eq_add_neg]

/-- Abstract commutative-algebra identity for the `(3, 1)` cocycle condition `d(ω_{ij}) = τ_j - τ_i`. -/
private lemma omega_dH_tau_alg {A : Type*} [CommRing A] [Algebra K A]
    {z G : Fin 5 → A} (heuler : ∑ s : Fin 5, (wt5 s : A) * z s * G s = 0)
    (hd : ∑ s : Fin 5, G s • KaehlerDifferential.D K A (z s) = 0)
    (i j : Fin 5) (R gi gj : A) (dR : Fin 5 → A) (dG : Fin 5 → Fin 5 → A)
    (hgi : G i * gi = 1) (hgj : G j * gj = 1)
    (hDR : KaehlerDifferential.D K A R = ∑ s : Fin 5, dR s • KaehlerDifferential.D K A (z s))
    (hDGi : KaehlerDifferential.D K A (G i) = ∑ s : Fin 5, dG i s • KaehlerDifferential.D K A (z s))
    (hDGj : KaehlerDifferential.D K A (G j) = ∑ s : Fin 5, dG j s • KaehlerDifferential.D K A (z s))
    (heuler_R : ∑ s : Fin 5, (wt5 s : A) * z s * dR s = (6 : A) * R)
    (heuler_Gi : ∑ s : Fin 5, (wt5 s : A) * z s * dG i s = ((6 - wt5 i : ℕ) : A) * G i)
    (heuler_Gj : ∑ s : Fin 5, (wt5 s : A) * z s * dG j s = ((6 - wt5 j : ℕ) : A) * G j)
    (hsymm : dG i j = dG j i) :
    deRhamDiff K A 2 ((-(R * gi * gj)) • ThetaForm z (fun s => KaehlerDifferential.D K A (z s)) i j) =
    (-(dR j * gj ^ 2 - R * dG j j * gj ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j -
    (-(dR i * gi ^ 2 - R * dG i i * gi ^ 3)) • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i := by
  have hgi' : gi * G i = 1 := by rwa [mul_comm]
  have hgj' : gj * G j = 1 := by rwa [mul_comm]
  let f : A := -(R * gi * gj)
  let fs : Fin 5 → A := fun s =>
    -(dR s * gi * gj - R * dG i s * gi ^ 2 * gj - R * dG j s * gi * gj ^ 2)
  have hDgi : KaehlerDifferential.D K A gi =
      -(gi ^ 2 • ∑ s : Fin 5, dG i s • KaehlerDifferential.D K A (z s)) := by
    have hprod := congrArg (KaehlerDifferential.D K A) hgi
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hDGi] at hprod
    have h1' : G i • KaehlerDifferential.D K A gi =
        -(gi • ∑ s : Fin 5, dG i s • KaehlerDifferential.D K A (z s)) :=
      eq_neg_of_add_eq_zero_left hprod
    rw [pow_two, mul_smul, ← smul_neg, ← h1', smul_smul, hgi', one_smul]
  have hDgj : KaehlerDifferential.D K A gj =
      -(gj ^ 2 • ∑ s : Fin 5, dG j s • KaehlerDifferential.D K A (z s)) := by
    have hprod := congrArg (KaehlerDifferential.D K A) hgj
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hDGj] at hprod
    have h1' : G j • KaehlerDifferential.D K A gj =
        -(gj • ∑ s : Fin 5, dG j s • KaehlerDifferential.D K A (z s)) :=
      eq_neg_of_add_eq_zero_left hprod
    rw [pow_two, mul_smul, ← smul_neg, ← h1', smul_smul, hgj', one_smul]
  have hdf : KaehlerDifferential.D K A f = ∑ s : Fin 5, fs s • KaehlerDifferential.D K A (z s) := by
    dsimp only [f]
    rw [map_neg, Derivation.leibniz, Derivation.leibniz, hDgi, hDgj, hDR]
    simp only [smul_add, smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only [fs]
    simp only [← neg_smul, ← add_smul]
    exact congrArg (· • KaehlerDifferential.D K A (z s)) (by ring)
  have heuler_f : ((6 - wt5 i - wt5 j : ℕ) : A) * f +
      ∑ s : Fin 5, (wt5 s : A) * z s * fs s = 0 := by
    have hsplit : ∑ s : Fin 5, (wt5 s : A) * z s * fs s =
        -( (∑ s : Fin 5, (wt5 s : A) * z s * dR s) * gi * gj -
           R * (∑ s : Fin 5, (wt5 s : A) * z s * dG i s) * gi ^ 2 * gj -
           R * (∑ s : Fin 5, (wt5 s : A) * z s * dG j s) * gi * gj ^ 2 ) := by
      simp only [fs, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hsplit, heuler_R, heuler_Gi, heuler_Gj]
    have hwi := wt5_le_two i; have hwj := wt5_le_two j
    have hcast : ((6 - wt5 i - wt5 j : ℕ) : A) + 6 = ((6 - wt5 i : ℕ) : A) + ((6 - wt5 j : ℕ) : A) := by
      have hnat' : (6 - wt5 i - wt5 j) + 6 = (6 - wt5 i) + (6 - wt5 j) := by omega
      have h1 := congrArg (Nat.cast (R := A)) hnat'
      push_cast at h1; exact h1
    have hgi2 : G i * gi ^ 2 = gi := by linear_combination gi * hgi
    have hgj2 : G j * gj ^ 2 = gj := by linear_combination gj * hgj
    linear_combination (-(R * gi * gj)) * hcast + (R * ((6 - wt5 i : ℕ) : A) * gj) * hgi2 +
      (R * ((6 - wt5 j : ℕ) : A) * gi) * hgj2
  rw [deRhamDiff_smul_ThetaForm z i j f fs hdf heuler_f]
  have hglue : gi • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i =
      gj • PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j := by
    have hg0 := PhiForm_glue (K := K) heuler hd i j
    have h1' := congrArg (fun x => (gi * gj) • x) hg0
    simp only [smul_smul] at h1'
    have hL : gi * gj * G j = gi := by linear_combination gi * hgj'
    have hR : gi * gj * G i = gj := by linear_combination gj * hgi'
    rw [hL, hR] at h1'; exact h1'
  let Φi := PhiForm z (fun s => KaehlerDifferential.D K A (z s)) i
  let Φj := PhiForm z (fun s => KaehlerDifferential.D K A (z s)) j
  let Ω := gi • Φi
  have hΩj : gj • Φj = Ω := hglue.symm
  have h1 : fs j • Φi = (-(dR j * gj - R * dG i j * gi * gj - R * dG j j * gj ^ 2)) • Ω := by
    dsimp only [fs, Ω]; rw [smul_smul]; exact congrArg (· • Φi) (by ring)
  have h2 : fs i • Φj = (-(dR i * gi - R * dG i i * gi ^ 2 - R * dG j i * gi * gj)) • Ω := by
    dsimp only [fs]; rw [← hΩj, smul_smul]; exact congrArg (· • Φj) (by ring)
  have hτj : (-(dR j * gj ^ 2 - R * dG j j * gj ^ 3)) • Φj =
      (-(dR j * gj - R * dG j j * gj ^ 2)) • Ω := by
    rw [← hΩj, smul_smul]; exact congrArg (· • Φj) (by ring)
  have hτi : (-(dR i * gi ^ 2 - R * dG i i * gi ^ 3)) • Φi =
      (-(dR i * gi - R * dG i i * gi ^ 2)) • Ω := by
    dsimp only [Ω]; rw [smul_smul]; exact congrArg (· • Φi) (by ring)
  rw [h1, h2, hτj, hτi]
  have hcoeff :
      -(dR j * gj - R * dG i j * gi * gj - R * dG j j * gj ^ 2) -
      -(dR i * gi - R * dG i i * gi ^ 2 - R * dG j i * gi * gj) =
      -(dR j * gj - R * dG j j * gj ^ 2) -
      -(dR i * gi - R * dG i i * gi ^ 2) := by
    rw [hsymm]; ring
  exact (sub_smul _ _ Ω).symm.trans ((congrArg (· • Ω) hcoeff).trans (sub_smul _ _ Ω))

lemma omegaSec_eq_with_hUZ (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUj : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (hUZ : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (omegaSec hH hP4 i j k hUi hUj : deRhamModule K (Sec (sTH hH) U) 2) =
      (-(RSec hH hP4 k hUZ * GInvSec hH i k hUi * GInvSec hH j k hUj)) •
        ThetaForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i j := rfl

private lemma tauSec_eq_with_hUZ (i : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (hUi : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (hUZ : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (Z_hom H k.castSucc)) :
    (tauSec hH hP4 i k hUi : deRhamModule K (Sec (sTH hH) U) 3) =
      (-(dRSec hH hP4 k hUZ i * GInvSec hH i k hUi ^ 2 -
        RSec hH hP4 k hUZ * dGSec hH k hUZ i i * GInvSec hH i k hUi ^ 3)) •
        PhiForm (zSec hH k hUZ) (fun s => KaehlerDifferential.D K (Sec (sTH hH) U) (zSec hH k hUZ s)) i := rfl

private lemma cechDeRham_totD_zero_succ_apply {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (n q : ℕ) (h : PLift (0 + (q + 1) = n + 1))
    (x : (cechDeRhamBicomplex sX cov).totObj n) (α : Fin (q + 1 + 1) → Fin cov.m) :
    (cechDeRhamBicomplex sX cov).totD n x 0 (q + 1) h α =
      ∑ m : Fin (q + 1 + 1), (-1 : ℤ) ^ m.1 •
        deRhamSecRes sX (opensInter_le_face cov.open_ α m) 0
          (x 0 q ⟨by have := h.down; omega⟩ (α ∘ m.succAbove)) := by
  rw [KBicomplex.totD_zero_succ]; rfl

private lemma cechDeRham_totD_succ_succ_apply {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (n p q : ℕ) (h : PLift ((p + 1) + (q + 1) = n + 1))
    (x : (cechDeRhamBicomplex sX cov).totObj n) (α : Fin (q + 1 + 1) → Fin cov.m) :
    (cechDeRhamBicomplex sX cov).totD n x (p + 1) (q + 1) h α =
      deRhamDiff K (Sec sX (cov.inter α)) p (x p (q + 1) ⟨by have := h.down; omega⟩ α) +
      (-1 : ℤ) ^ (p + 1) •
        (∑ m : Fin (q + 1 + 1), (-1 : ℤ) ^ m.1 •
          deRhamSecRes sX (opensInter_le_face cov.open_ α m) (p + 1)
            (x (p + 1) q ⟨by have := h.down; omega⟩ (α ∘ m.succAbove))) := by
  rw [KBicomplex.totD_succ_succ]; rfl

private lemma cechDeRham_totD_succ_zero_apply {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (n p : ℕ) (h : PLift ((p + 1) + 0 = n + 1))
    (x : (cechDeRhamBicomplex sX cov).totObj n) (α : Fin 1 → Fin cov.m) :
    (cechDeRhamBicomplex sX cov).totD n x (p + 1) 0 h α =
      deRhamDiff K (Sec sX (cov.inter α)) p (x p 0 ⟨by have := h.down; omega⟩ α) := by
  rw [KBicomplex.totD_succ_zero]; rfl

private lemma cechDeRham_totD_0_4_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 5 → Fin cov.m)
    (h03 : ∀ β, x 0 3 ⟨by omega⟩ β = 0) :
    (cechDeRhamBicomplex sX cov).totD 3 x 0 4 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_zero_succ_apply sX cov 3 3 ⟨rfl⟩ x α]
  exact Finset.sum_eq_zero fun m _ => by rw [h03, map_zero, zsmul_zero]

private lemma cechDeRham_totD_1_3_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 4 → Fin cov.m)
    (h03 : x 0 3 ⟨by omega⟩ α = 0) (h12 : ∀ β, x 1 2 ⟨by omega⟩ β = 0) :
    (cechDeRhamBicomplex sX cov).totD 3 x 1 3 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 0 2 ⟨rfl⟩ x α, h03, map_zero, zero_add]
  have hs : (∑ m : Fin 4, (-1 : ℤ) ^ m.1 •
      deRhamSecRes sX (opensInter_le_face cov.open_ α m) 1 (x 1 2 ⟨by omega⟩ (α ∘ m.succAbove))) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [h12, map_zero, zsmul_zero]
  rw [hs, zsmul_zero]

private lemma cechDeRham_totD_2_2_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 3 → Fin cov.m)
    (h12 : x 1 2 ⟨by omega⟩ α = 0)
    (v0 v1 v2 : deRhamSec sX (cov.inter α) 2)
    (hf0 : deRhamSecRes sX (opensInter_le_face cov.open_ α 0) 2 (x 2 1 ⟨rfl⟩ (α ∘ (0 : Fin 3).succAbove)) = v0)
    (hf1 : deRhamSecRes sX (opensInter_le_face cov.open_ α 1) 2 (x 2 1 ⟨rfl⟩ (α ∘ (1 : Fin 3).succAbove)) = v1)
    (hf2 : deRhamSecRes sX (opensInter_le_face cov.open_ α 2) 2 (x 2 1 ⟨rfl⟩ (α ∘ (2 : Fin 3).succAbove)) = v2)
    (hsum : v0 + (-v1) + v2 = 0) :
    (cechDeRhamBicomplex sX cov).totD 3 x 2 2 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 1 1 ⟨rfl⟩ x α, h12, map_zero, zero_add,
    show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_zsmul, Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, show (-1 : ℤ) ^ 2 = 1 by decide]
  rw [hf0, hf1, hf2, hsum]

private lemma cechDiff_2_1_eq_zero_of_totD {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3)
    (h12 : ∀ α, x 1 2 ⟨by omega⟩ α = 0)
    (h22 : ∀ α, (cechDeRhamBicomplex sX cov).totD 3 x 2 2 ⟨rfl⟩ α = 0) :
    cechDiff sX cov.open_ 2 1 (x 2 1 ⟨rfl⟩) = 0 := by
  funext α
  have h := h22 α
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 1 1 ⟨rfl⟩ x α, h12 α, map_zero, zero_add,
    show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_zsmul] at h
  exact h

private lemma cechDeRham_totD_3_1_eq_zero {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (cov : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX cov).totObj 3) (α : Fin 2 → Fin cov.m)
    (w : deRhamSec sX (cov.inter α) 2) (t0 t1 : deRhamSec sX (cov.inter α) 3)
    (hw : x 2 1 ⟨rfl⟩ α = w)
    (ht0 : deRhamSecRes sX (opensInter_le_face cov.open_ α 0) 3 (x 3 0 ⟨rfl⟩ (α ∘ (0 : Fin 2).succAbove)) = t0)
    (ht1 : deRhamSecRes sX (opensInter_le_face cov.open_ α 1) 3 (x 3 0 ⟨rfl⟩ (α ∘ (1 : Fin 2).succAbove)) = t1)
    (heq : deRhamDiff K (Sec sX (cov.inter α)) 2 w = t0 - t1) :
    (cechDeRhamBicomplex sX cov).totD 3 x 3 1 ⟨rfl⟩ α = 0 := by
  rw [cechDeRham_totD_succ_succ_apply sX cov 3 2 0 ⟨rfl⟩ x α,
    show (-1 : ℤ) ^ (2 + 1) = -1 by decide, neg_one_zsmul, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  rw [hw, ht0, ht1, heq, sub_self]

private lemma omegaSec_cocycle_on_open (i j r : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (h0 : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (h1k : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc))
    (h2k : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H r * Z_hom H k.castSucc)) :
    omegaSec hH hP4 j r k h1k h2k + -(omegaSec hH hP4 i r k h0 h2k) + omegaSec hH hP4 i j k h0 h1k = 0 := by
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  rw [omegaSec_eq_with_hUZ hH hP4 j r k h1k h2k hUZ,
      omegaSec_eq_with_hUZ hH hP4 i r k h0 h2k hUZ,
      omegaSec_eq_with_hUZ hH hP4 i j k h0 h1k hUZ]
  exact omega_cocycle_alg (euler_GSec hH k hUZ) (sum_GSec_dzSec hH k hUZ) i j r
    (RSec hH hP4 k hUZ) (GInvSec hH i k h0) (GInvSec hH j k h1k) (GInvSec hH r k h2k)
    (GInvSec_mul_GSec hH i k h0) (GInvSec_mul_GSec hH j k h1k) (GInvSec_mul_GSec hH r k h2k)

private lemma omegaSec_dH_tau_on_open (i j : Fin 5) (k : Fin 4) {U : (THScheme hH).Opens}
    (h0 : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc))
    (h1k : letI := CyclicGradRing.gradedRing hH
      U ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H k.castSucc)) :
    deRhamDiff K (Sec (sTH hH) U) 2 (omegaSec hH hP4 i j k h0 h1k) =
      tauSec hH hP4 j k h1k - tauSec hH hP4 i k h0 := by
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  rw [omegaSec_eq_with_hUZ hH hP4 i j k h0 h1k hUZ,
      tauSec_eq_with_hUZ hH hP4 j k h1k hUZ,
      tauSec_eq_with_hUZ hH hP4 i k h0 hUZ]
  exact omega_dH_tau_alg (euler_GSec hH k hUZ) (sum_GSec_dzSec hH k hUZ) i j
    (RSec hH hP4 k hUZ) (GInvSec hH i k h0) (GInvSec hH j k h1k)
    (dRSec hH hP4 k hUZ) (dGSec hH k hUZ)
    (GSec_mul_GInvSec hH i k h0) (GSec_mul_GInvSec hH j k h1k)
    (kaehler_D_RSec hH hP4 k hUZ) (kaehler_D_GSec hH k hUZ i) (kaehler_D_GSec hH k hUZ j)
    (euler_RSec hH hP4 k hUZ) (euler_dGSec hH k hUZ i) (euler_dGSec hH k hUZ j)
    (dGSec_symm hH k hUZ i j)

lemma omegaR_cochain_0_3 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 4 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 0 3 ⟨by omega⟩ α = 0 := rfl

lemma omegaR_cochain_1_2 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 3 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 1 2 ⟨by omega⟩ α = 0 := rfl

lemma omegaR_cochain_2_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin (cov16 hH h6 hSmooth).m) :
    let h0 := opensInter_le (cov16 hH h6 hSmooth).open_ α 0
    let h1 := opensInter_le (cov16 hH h6 hSmooth).open_ α 1
    let h1k := le_basicOpen_gk_of_le hH (idxI (α 1)) (idxK (α 0)) (idxK (α 1)) h1
      (h0.trans (basicOpen_gk_le_Z hH (idxI (α 0)) (idxK (α 0))))
    omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩ α =
      omegaSec hH hP4 (idxI (α 0)) (idxI (α 1)) (idxK (α 0)) h0 h1k := rfl

lemma omegaR_cochain_3_0 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 1 → Fin (cov16 hH h6 hSmooth).m) :
    omegaR_cochain hH hP4 h6 hSmooth 3 0 ⟨rfl⟩ α =
      tauSec hH hP4 (idxI (α 0)) (idxK (α 0)) (opensInter_le _ α 0) := rfl

private theorem omegaR_cochain_closed_2_2 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 3 → Fin (cov16 hH h6 hSmooth).m) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3
      (omegaR_cochain hH hP4 h6 hSmooth) 2 2 ⟨rfl⟩ α = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let cov := cov16 hH h6 hSmooth
  let a := α 0; let b := α 1; let c := α 2
  let i := idxI a; let j := idxI b; let r := idxI c; let k := idxK a
  have h0 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc) :=
    opensInter_le cov.open_ α 0
  have h1 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H (idxK b).castSucc) :=
    opensInter_le cov.open_ α 1
  have h2 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H r * Z_hom H (idxK c).castSucc) :=
    opensInter_le cov.open_ α 2
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  have h1k := le_basicOpen_gk_of_le hH j k (idxK b) h1 hUZ
  have h2k := le_basicOpen_gk_of_le hH r k (idxK c) h2 hUZ
  refine cechDeRham_totD_2_2_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
    (omegaR_cochain_1_2 hH hP4 h6 hSmooth α)
    (omegaSec hH hP4 j r k h1k h2k) (omegaSec hH hP4 i r k h0 h2k) (omegaSec hH hP4 i j k h0 h1k)
    ?_ ?_ ?_ (omegaSec_cocycle_on_open hH hP4 i j r k h0 h1k h2k)
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 0) 2)
      (omegaR_cochain_2_1 hH hP4 h6 hSmooth (α ∘ (0 : Fin 3).succAbove))).trans
      ((omegaSec_res hH hP4 j r (idxK b) (opensInter_le_face cov.open_ α 0) _ _).trans
        (omegaSec_chart_change hH hP4 j r k (idxK b) h1k h2k _ _))
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 1) 2)
      (omegaR_cochain_2_1 hH hP4 h6 hSmooth (α ∘ (1 : Fin 3).succAbove))).trans
      (omegaSec_res hH hP4 i r k (opensInter_le_face cov.open_ α 1) _ _)
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 2) 2)
      (omegaR_cochain_2_1 hH hP4 h6 hSmooth (α ∘ (2 : Fin 3).succAbove))).trans
      (omegaSec_res hH hP4 i j k (opensInter_le_face cov.open_ α 2) _ _)

/-- The `(2, 1)` component of `omegaR_cochain` is a Čech 1-cocycle in `Z¹(cov16, Ω²)`. -/
theorem cechDiff_omegaR_cochain_2_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    cechDiff (sTH hH) (cov16 hH h6 hSmooth).open_ 2 1
      (omegaR_cochain hH hP4 h6 hSmooth 2 1 ⟨rfl⟩) = 0 :=
  cechDiff_2_1_eq_zero_of_totD (sTH hH) (cov16 hH h6 hSmooth) (omegaR_cochain hH hP4 h6 hSmooth)
    (omegaR_cochain_1_2 hH hP4 h6 hSmooth) (omegaR_cochain_closed_2_2 hH hP4 h6 hSmooth)

private theorem omegaR_cochain_closed_3_1 (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H))
    (α : Fin 2 → Fin (cov16 hH h6 hSmooth).m) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3
      (omegaR_cochain hH hP4 h6 hSmooth) 3 1 ⟨rfl⟩ α = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let cov := cov16 hH h6 hSmooth
  let a := α 0; let b := α 1; let i := idxI a; let j := idxI b; let k := idxK a
  have h0 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H i * Z_hom H k.castSucc) :=
    opensInter_le cov.open_ α 0
  have h1 : cov.inter α ≤ Proj.basicOpen (CyclicGradRing.grade K H) (G_hom H j * Z_hom H (idxK b).castSucc) :=
    opensInter_le cov.open_ α 1
  have hUZ := h0.trans (basicOpen_gk_le_Z hH i k)
  have h1k := le_basicOpen_gk_of_le hH j k (idxK b) h1 hUZ
  refine cechDeRham_totD_3_1_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
    (omegaSec hH hP4 i j k h0 h1k) (tauSec hH hP4 j k h1k) (tauSec hH hP4 i k h0)
    (omegaR_cochain_2_1 hH hP4 h6 hSmooth α) ?_ ?_ (omegaSec_dH_tau_on_open hH hP4 i j k h0 h1k)
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 0) 3)
      (omegaR_cochain_3_0 hH hP4 h6 hSmooth (α ∘ (0 : Fin 2).succAbove))).trans
      ((tauSec_res hH hP4 j (idxK b) (opensInter_le_face cov.open_ α 0) _).trans
        (tauSec_chart_change hH hP4 j k (idxK b) h1k _))
  · exact (congrArg (deRhamSecRes (sTH hH) (opensInter_le_face cov.open_ α 1) 3)
      (omegaR_cochain_3_0 hH hP4 h6 hSmooth (α ∘ (1 : Fin 2).succAbove))).trans
      (tauSec_res hH hP4 i k (opensInter_le_face cov.open_ α 1) _)

/-- **Main Cocycle Theorem:** `totD 3 (omegaR_cochain) = 0`!
Proved purely algebraically from (L1)–(L5):
- `(2, 2)`: `dV(ω) = 0` via **(L3)** (`ThetaForm_cocycle`),
- `(3, 1)`: `d(ω) - dV(τ) = 0` via **(L4)** (`deRhamDiff_smul_ThetaForm`) + **(L2)** (`PhiForm_glue`) + `dGSec_symm`,
- `(4, 0)`: `d(τ) = 0` via **(L5)** (`deRhamSec_four_eq_zero_on_cov16`). -/
theorem omegaR_cochain_closed (h6 : IsUnit (6 : K))
    (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    (cechDeRhamBicomplex (sTH hH) (cov16 hH h6 hSmooth)).totD 3 (omegaR_cochain hH hP4 h6 hSmooth) = 0 := by
  let _ : GradedRing (CyclicGradRing.grade K H) := CyclicGradRing.gradedRing hH
  let cov := cov16 hH h6 hSmooth
  funext p q h α
  have hsum : p + q = 4 := h.down
  have hp4 : p ≤ 4 := by omega
  interval_cases p
  · have hq4 : q = 4 := by omega
    subst hq4
    exact cechDeRham_totD_0_4_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
      (omegaR_cochain_0_3 hH hP4 h6 hSmooth)
  · have hq3 : q = 3 := by omega
    subst hq3
    exact cechDeRham_totD_1_3_eq_zero (sTH hH) cov (omegaR_cochain hH hP4 h6 hSmooth) α
      (omegaR_cochain_0_3 hH hP4 h6 hSmooth α) (omegaR_cochain_1_2 hH hP4 h6 hSmooth)
  · have hq2 : q = 2 := by omega
    subst hq2
    exact omegaR_cochain_closed_2_2 hH hP4 h6 hSmooth α
  · have hq1 : q = 1 := by omega
    subst hq1
    exact omegaR_cochain_closed_3_1 hH hP4 h6 hSmooth α
  · have hq0 : q = 0 := by omega
    subst hq0
    have hUeq : cov.inter α = cov.open_ (α 0) := by
      apply Opens.ext; ext x
      change x ∈ opensInter cov.open_ α ↔ x ∈ cov.open_ (α 0)
      rw [mem_opensInter]
      exact ⟨fun hx => hx 0, fun hx m => by fin_cases m; exact hx⟩
    have hvan : ∀ ω : deRhamSec (sTH hH) (cov.inter α) 4, ω = 0 := by
      rw [hUeq]; exact deRhamSec_four_eq_zero_on_cov16 hH h6 hSmooth (α 0)
    exact hvan _

end CocycleSec

end SmoothThreefoldProof

private theorem cocycleBundle_proof : CocycleBundle where
  dGSec_symm := @dGSec_symm
  RSec_eq_aeval_mul := @RSec_eq_aeval_mul
  dRSec_castSucc := @dRSec_castSucc
  dRSec_last := @dRSec_last
  kaehler_D_RSec := @kaehler_D_RSec
  kaehler_D_GSec := @kaehler_D_GSec
  euler_RSec := @euler_RSec
  euler_dGSec := @euler_dGSec
  tauSec_res := @tauSec_res
  omegaSec_res := @omegaSec_res
  GInvSec_chart_change := @GInvSec_chart_change
  tauSec_chart_change := @tauSec_chart_change
  omegaSec_chart_change := @omegaSec_chart_change
  omegaSec_eq_with_hUZ := @omegaSec_eq_with_hUZ
  cechDiff_omegaR_cochain_2_1 := @cechDiff_omegaR_cochain_2_1
  omegaR_cochain_closed := @omegaR_cochain_closed

end CocycleProof

end FptCechOmegaLift

theorem solution : FptCechOmegaLift.CocycleBundle :=
  FptCechOmegaLift.cocycleBundle_proof
