-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_pair
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:54:40.790619+00:00
-- url     : https://prove2.me/submissions/c8f7e60f-7dfe-4b19-bc07-45a21380374b

import Definitions.hex_73.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_OpenPairHelper

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenPairProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma openTH_hside_sq_base (hH : H.IsHomogeneous 6) (i j r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q)
    (a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X r * H)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X j * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K j) hH6
    openTH_iotaIJ hH i j ((tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij).symm
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
        (ofBaseGraded_mul_eq _ _ _ hmul)
        (tkAwayXiGEquivCubicExt K H hH r H hH6 (CubicExt.ofBase (K := K) a)))) =
      cubicExtMapOfEq (openTH_locrToLij H i j r q hmul) (openTH_locrToLij_algebraMap H i j r q hmul H)
        (openTH_iotaCub hH r (CubicExt.ofBase (K := K) a)) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 hGij
  let Lij := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))
  let locrToLij := openTH_locrToLij H i j r q hmul
  have h0 : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
      (ofBaseGraded_mul_eq _ _ _ hmul)
      (tkAwayXiGEquivCubicExt K H hH r H hH6 (CubicExt.ofBase (K := K) a)) =
      tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij
        (CubicExt.ofBase (K := K) (projAwayMapAlg (p3ZeroEquiv K) hq hmul a)) := by
    rw [tkAwayXiGEquivCubicExt_ofBase, tkAwayXiGEquivCubicExt_ofBase]
    obtain ⟨n, P, hP, rfl⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)
    apply HomogeneousLocalization.val_injective
    have h1 : projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X r * H)
        (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6) n P hP) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6))
          n (ofBaseGraded K H P) ((ofBaseGraded K H).map_mem hP) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    have h2 : projAwayMapAlg (p3ZeroEquiv K) hq hmul
        (HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6) n P hP) =
        HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij) n (P * q ^ n) (by
          have h1 := SetLike.mul_mem_graded hP (SetLike.pow_mem_graded n hq)
          have hdeg : n • (1 + 6) + n • 1 = n • (1 + 7) := by simp only [smul_eq_mul]; omega
          rwa [hdeg] at h1) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    rw [h1, h2, val_projAwayMapAlg, val_projAwayMapGraded]
    have hnum : ofBaseGraded K H P * ofBaseGraded K H q ^ n = ofBaseGraded K H (P * q ^ n) := by
      rw [map_mul, map_pow]
    exact congrArg (fun num => Localization.mk num _) hnum
  rw [h0, AlgEquiv.symm_apply_apply]
  apply CubicExt.ext
  · change (projAwayMapAlg (p3ZeroEquiv K) hq hmul a).val = locrToLij a.val
    obtain ⟨n, P, hP, rfl⟩ := a.mk_surjective (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)
    rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]
    apply ((openTH_isUnit_XrH_Lij H i j r q hmul).pow n).mul_right_cancel
    have hlift_r : locrToLij (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) ((MvPolynomial.X r * H) ^ n)) =
        algebraMap (Poly4 K) Lij (MvPolynomial.X r * H) ^ n := by
      dsimp only [locrToLij]
      rw [map_pow, map_pow, openTH_locrToLij_algebraMap H i j r q hmul]
    have hcan : (Localization.mk P (⟨(MvPolynomial.X r * H) ^ n, ⟨n, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X r * H)) : Localization.Away (MvPolynomial.X r * H)) *
        algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) ((MvPolynomial.X r * H) ^ n) =
        algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) P := by
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
    have hR : locrToLij (Localization.mk P (⟨(MvPolynomial.X r * H) ^ n, ⟨n, rfl⟩⟩ :
          Submonoid.powers (MvPolynomial.X r * H))) *
        algebraMap (Poly4 K) Lij (MvPolynomial.X r * H) ^ n = algebraMap (Poly4 K) Lij P := by
      rw [← hlift_r, ← map_mul, hcan]
      exact openTH_locrToLij_algebraMap H i j r q hmul P
    refine Eq.trans ?_ hR.symm
    rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
    erw [Localization.mk_mul]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, mul_one]; rw [hmul, mul_pow]; ring
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase]
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase]

private lemma tkAwayXiGEquivCubicExt_uElem (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ}
    (G : Poly4 K) (hG : G ∈ P3Grad K e) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    tkAwayXiGEquivCubicExt K H hH i G hG CubicExt.uElem = uInAway K H hH i G hG := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  change projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) 0 +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) 1 * uInAway K H hH i G hG +
      projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * G) 0 * uInAway K H hH i G hG ^ 2 = _
  simp

private lemma openTH_hside_sq_u (hH : H.IsHomogeneous 6) (i j r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X j * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K j) hH6
    openTH_iotaIJ hH i j ((tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij).symm
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
        (ofBaseGraded_mul_eq _ _ _ hmul)
        (tkAwayXiGEquivCubicExt K H hH r H hH6 CubicExt.uElem))) =
      cubicExtMapOfEq (openTH_locrToLij H i j r q hmul) (openTH_locrToLij_algebraMap H i j r q hmul H)
        (openTH_iotaCub hH r CubicExt.uElem) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 hGij
  let Lij := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))
  let locrToLij := openTH_locrToLij H i j r q hmul
  let ratio : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H)) :=
    HomogeneousLocalization.Away.mk (P3Grad K) (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij)
      2 (MvPolynomial.X i ^ 2 * q ^ 2 * H ^ 2) (by
        have h1 := SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 (mem_P3Grad_X K i))
          (SetLike.mul_mem_graded (SetLike.pow_mem_graded 2 hq) (SetLike.pow_mem_graded 2 hH6))
        simpa [smul_eq_mul, mul_add, add_assoc, mul_assoc] using h1)
  have h0 : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
      (ofBaseGraded_mul_eq _ _ _ hmul)
      (tkAwayXiGEquivCubicExt K H hH r H hH6 CubicExt.uElem) =
      tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij
        (CubicExt.ofBase (K := K) ratio * CubicExt.uElem) := by
    apply HomogeneousLocalization.val_injective
    have hL1 := tkAwayXiGEquivCubicExt_uElem hH r H hH6
    have hR1 : tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij
        (CubicExt.ofBase (K := K) ratio * CubicExt.uElem) =
        projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio * uInAway K H hH i (MvPolynomial.X j * H) hGij := by
      rw [map_mul (tkAwayXiGEquivCubicExt K H hH i (MvPolynomial.X j * H) hGij),
          tkAwayXiGEquivCubicExt_ofBase, tkAwayXiGEquivCubicExt_uElem hH i (MvPolynomial.X j * H) hGij]
    have hLv : (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq)
        (ofBaseGraded_mul_eq _ _ _ hmul) (uInAway K H hH r H hH6)).val =
        Localization.mk (CubicExt.uElem * ofBaseGraded K H (H ^ 2) * ofBaseGraded K H q ^ 2)
          (⟨ofBaseGraded K H (MvPolynomial.X i * (MvPolynomial.X j * H)) ^ 2, ⟨2, rfl⟩⟩ : Submonoid.powers _) :=
      val_projAwayMapAlg (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6))
        ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul) 2 _ _
    have hRv1 : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio).val =
        Localization.mk (ofBaseGraded K H (MvPolynomial.X i ^ 2 * q ^ 2 * H ^ 2))
          (⟨ofBaseGraded K H (MvPolynomial.X i * (MvPolynomial.X j * H)) ^ 2, ⟨2, rfl⟩⟩ : Submonoid.powers _) :=
      val_projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
        (SetLike.mul_mem_graded (mem_P3Grad_X K i) hGij) 2 _ _
    have hRv : (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio * uInAway K H hH i (MvPolynomial.X j * H) hGij).val =
        (projAwayMapGraded (p3ZeroEquiv K) (tkZeroEquiv K H) (ofBaseGraded K H) (ofBaseGraded_zeroEquiv K H)
          (MvPolynomial.X i * (MvPolynomial.X j * H)) ratio).val * (uInAway K H hH i (MvPolynomial.X j * H) hGij).val :=
      ProjSecAway.val_mul (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X i * (MvPolynomial.X j * H))) _ _
    rw [hL1, hR1]
    refine hLv.trans (Eq.trans ?_ hRv.symm)
    rw [hRv1]
    dsimp only [uInAway]
    rw [HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, map_mul, map_pow]
    let xi : CubicExt H := ofBaseGraded K H (MvPolynomial.X i)
    let xj : CubicExt H := ofBaseGraded K H (MvPolynomial.X j)
    let hH' : CubicExt H := ofBaseGraded K H H
    let q' : CubicExt H := ofBaseGraded K H q
    let u : CubicExt H := CubicExt.uElem (h := H)
    change ((xi * (xj * hH')) ^ 2 * (xi * (xj * hH')) ^ 2) * (u * hH' ^ 2 * q' ^ 2) =
      (xi * (xj * hH')) ^ 2 * (xi ^ 2 * q' ^ 2 * hH' ^ 2 * (u * (xj * hH') ^ 2))
    ring
  rw [h0, AlgEquiv.symm_apply_apply]
  apply CubicExt.ext
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase, CubicExt.uElem, CubicExt.mul_p0]
  · simp only [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, AlgHom.coe_mk, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, CubicExt.mul_p1, CubicExt.ofBase, CubicExt.uElem,
      mul_zero, add_zero, map_one, mul_one, map_pow]
    change (openTH_xiIJ H i j) ^ 2 * (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)) (ratio - 0)) =
      (locrToLij (openTH_xi H r)) ^ 2
    rw [sub_zero]
    change (openTH_xiIJ H i j) ^ 2 * ratio.val = (locrToLij (openTH_xi H r)) ^ 2
    have hξr : locrToLij (openTH_xi H r) =
        Localization.mk (H * q) (⟨MvPolynomial.X i * (MvPolynomial.X j * H), ⟨1, pow_one _⟩⟩ :
          Submonoid.powers (MvPolynomial.X i * (MvPolynomial.X j * H))) := by
      apply (openTH_isUnit_XrH_Lij H i j r q hmul).mul_right_cancel
      have hcan : openTH_xi H r * algebraMap (Poly4 K) _ (MvPolynomial.X r * H) = algebraMap (Poly4 K) _ H := by
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
        dsimp only [openTH_xi]
        rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; ring⟩
      have hL : locrToLij (openTH_xi H r) * algebraMap (Poly4 K) Lij (MvPolynomial.X r * H) =
          algebraMap (Poly4 K) Lij H := by
        rw [← openTH_locrToLij_algebraMap H i j r q hmul (MvPolynomial.X r * H), ← map_mul, hcan]
        exact openTH_locrToLij_algebraMap H i j r q hmul H
      refine hL.trans ?_
      rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap]
      erw [Localization.mk_mul]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩; simp only [OneMemClass.coe_one, one_mul, mul_one]; rw [hmul]; ring
    rw [hξr]; dsimp only [openTH_xiIJ, ratio]
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_pow, Localization.mk_pow,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, mul_pow]
    ring
  · simp [openTH_iotaIJ, openTH_iotaCub, cubicExtMapOfEq, CubicExt.ofBase, CubicExt.uElem, CubicExt.mul_p2]

lemma openTH_eIJ_symm_res_eVi (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r)
    (x : CubicExt (hInAway K H hH r H (mem_P3Grad_of_isHomog K hH))) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
    have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
    (openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x)) =
      (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm
        (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
          (tkAwayXiGEquivCubicExt K H hH r H hH6 x)) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  intro hH6 hGij
  have hmono : Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))) ≤
      Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H (MvPolynomial.X r * H)) :=
    Proj.basicOpen_mono (cyclicGrading K H) _ _ ⟨ofBaseGraded K H q, ofBaseGraded_mul_eq _ _ _ hmul⟩
  have hres := projBasicOpenSecEquiv_res (tkZeroEquiv K H)
    ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)) (by omega)
    ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul) hmono
    (tkAwayXiGEquivCubicExt K H hH r H hH6 x)
  refine (openTH_eIJ hH β).symm_apply_eq.mpr ?_
  have hL : secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))
        (secRes (sProj (tkZeroEquiv K H)) hmono
          (projBasicOpenSecEquiv (tkZeroEquiv K H)
            ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)) (by omega)
            (tkAwayXiGEquivCubicExt K H hH r H hH6 x))) =
      secRes (sT K H hH) hle (openTH_eVi hH r x) :=
    congrArg (fun φ => φ (projBasicOpenSecEquiv (tkZeroEquiv K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)) (by omega)
      (tkAwayXiGEquivCubicExt K H hH r H hH6 x)))
      (secRes_comp (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β)) hmono)
  have hres' := congrArg (secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))) hres
  have hR : openTH_eIJ hH β ((tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
        (tkAwayXiGEquivCubicExt K H hH r H hH6 x))) =
      secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))
        (projBasicOpenSecEquiv (tkZeroEquiv K H)
          ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)) (by omega)
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
            (tkAwayXiGEquivCubicExt K H hH r H hH6 x))) :=
    congrArg (fun a => secRes (sProj (tkZeroEquiv K H)) (le_of_eq (openTH_opensInter_pair hH β))
      (projBasicOpenSecEquiv (tkZeroEquiv K H)
        ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)) (by omega) a))
      ((tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).apply_symm_apply _)
  exact hL.symm.trans (hres'.trans hR.symm)

private lemma openTH_hside_sq (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    (openTH_iotaIJ hH (β 0) (β 1)).comp
        (((openTH_eIJ hH β).symm.toAlgHom.comp (secRes (sT K H hH) hle)).comp (openTH_eVi hH r).toAlgHom) =
      (cubicExtMapOfEq (openTH_locrToLij H (β 0) (β 1) r q hmul)
        (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H)).comp (openTH_iotaCub hH r) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
  apply AlgHom.ext; intro x
  change openTH_iotaIJ hH (β 0) (β 1) ((openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x))) =
    cubicExtMapOfEq (openTH_locrToLij H (β 0) (β 1) r q hmul)
      (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H) (openTH_iotaCub hH r x)
  rw [openTH_eIJ_symm_res_eVi hH β r q hq hmul hle x]
  have hx_dec : x = CubicExt.ofBase (K := K) x.p0 + CubicExt.ofBase (K := K) x.p1 * CubicExt.uElem +
      CubicExt.ofBase (K := K) x.p2 * CubicExt.uElem ^ 2 := by
    apply CubicExt.ext <;> simp [CubicExt.ofBase, CubicExt.uElem, pow_two,
      CubicExt.add_p0, CubicExt.add_p1, CubicExt.add_p2, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2]
  let φL := (openTH_iotaIJ hH (β 0) (β 1)).comp
    ((tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).symm.toAlgHom.comp
      ((projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)).comp
        (tkAwayXiGEquivCubicExt K H hH r H hH6).toAlgHom))
  let φR := (cubicExtMapOfEq (openTH_locrToLij H (β 0) (β 1) r q hmul)
      (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H)).comp (openTH_iotaCub hH r)
  have hbase : ∀ a : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X r * H),
      φL (CubicExt.ofBase (K := K) a) = φR (CubicExt.ofBase (K := K) a) :=
    openTH_hside_sq_base hH (β 0) (β 1) r q hq hmul
  have hu : φL CubicExt.uElem = φR CubicExt.uElem :=
    openTH_hside_sq_u hH (β 0) (β 1) r q hq hmul
  change φL x = φR x
  rw [hx_dec, map_add, map_add, map_mul, map_mul, map_pow, map_add, map_add, map_mul, map_mul, map_pow,
      hbase x.p0, hbase x.p1, hbase x.p2, hu]

omit [CharZero K] in
private lemma openTH_locrToLij_comp_locHToXiH (H : Poly4 K) (i j r : Fin 4) (q : Poly4 K)
    (hmul : MvPolynomial.X i * (MvPolynomial.X j * H) = (MvPolynomial.X r * H) * q) :
    (openTH_locrToLij H i j r q hmul).comp (openTH_locHToXiH H r) = openTH_locHToLij H i j := by
  let Lij := Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))
  let locrToLij := openTH_locrToLij H i j r q hmul
  apply AlgHom.ext; intro a
  obtain ⟨⟨P, _, n, rfl⟩, ha⟩ := IsLocalization.surj (Submonoid.powers H) a
  apply ((openTH_isUnit_H_Lij H i j).pow n).mul_right_cancel
  have h1' : locrToLij (openTH_locHToXiH H r (algebraMap (Poly4 K) (PolyLoc H) (H ^ n))) =
      algebraMap (Poly4 K) Lij H ^ n := by
    rw [map_pow, map_pow, map_pow]; congr 1
    change locrToLij (openTH_locHToXiH H r (toPolyLoc H H)) = _
    rw [openTH_locHToXiH_toPolyLoc H r H, openTH_locrToLij_algebraMap H i j r q hmul H]
  have h2' : openTH_locHToLij H i j (algebraMap (Poly4 K) (PolyLoc H) (H ^ n)) =
      algebraMap (Poly4 K) Lij H ^ n := by
    rw [map_pow, map_pow]; congr 1; exact IsLocalization.Away.lift_eq H (openTH_isUnit_H_Lij H i j) H
  change locrToLij (openTH_locHToXiH H r a) * _ = openTH_locHToLij H i j a * _
  conv_lhs => rw [← h1', ← map_mul, ← map_mul, ha]
  conv_rhs => rw [← h2', ← map_mul, ha]
  change locrToLij (openTH_locHToXiH H r (toPolyLoc H P)) =
    IsLocalization.Away.lift H (openTH_isUnit_H_Lij H i j) (algebraMap (Poly4 K) _ P)
  rw [openTH_locHToXiH_toPolyLoc H r P, openTH_locrToLij_algebraMap H i j r q hmul P,
      IsLocalization.Away.lift_eq]

lemma openTH_hside (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    let Lij := Localization.Away (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))
    deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p
      (deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
        (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r))) =
      ⟨CubicExt.uElem (h := algebraMap (Poly4 K) Lij H) •
        (deRhamMap (CubicExt.ofBase (K := K) (h := algebraMap (Poly4 K) Lij H)) p
          (deRhamMap (openTH_locHToLij H (β 0) (β 1)) p α.1.1)).1,
       Submodule.smul_mem _ _ (deRhamMap _ p _).2⟩ := by
  intro Lij
  let locrToLij := openTH_locrToLij H (β 0) (β 1) r q hmul
  let cMap := cubicExtMapOfEq locrToLij (openTH_locrToLij_algebraMap H (β 0) (β 1) r q hmul H)
  let z : deRhamModule K (CubicExt (hInAway K H hH r H (mem_P3Grad_of_isHomog K hH))) p :=
    (etale_twisted_equiv (openTH_hhu hH r) ζ hζ p (deRhamMap (openTH_rho hH r) p α.1.1)).1
  have h1 : deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p
      (deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
        (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r))) =
      deRhamMap cMap p (deRhamMap (openTH_iotaCub hH r) p z) :=
    deRhamMap_four_square (openTH_iotaIJ hH (β 0) (β 1)) (openTH_eIJ hH β).symm.toAlgHom
      (secRes (sT K H hH) hle) (openTH_eVi hH r).toAlgHom cMap (openTH_iotaCub hH r)
      (openTH_hside_sq hH β r q hq hmul hle) p z
  refine h1.trans (Subtype.ext ?_)
  exact deRhamAlgMap_hside_chain (openTH_iotaCub hH r) cMap
    (projSecToLocAway K (MvPolynomial.X r * H)) locrToLij
    (openTH_locHToLij H (β 0) (β 1)) (openTH_locHToXiH H r)
    ((algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X r * H)) (MvPolynomial.X r)) ^ 2)
    (openTH_iotaCub_u_mul_xi_sq hH r)
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaCub, CubicExt.ofBase])
    (by apply CubicExt.ext <;> simp [cMap, cubicExtMapOfEq, CubicExt.uElem])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [cMap, cubicExtMapOfEq, CubicExt.ofBase])
    (openTH_locrToLij_comp_locHToXiH H (β 0) (β 1) r q hmul)
    (deRhamMap (openTH_rho hH r) p α.1.1).1 α.1.1.1
    (congrArg Subtype.val (openTH_rho_scale hH p r α))

lemma openTH_iotaIJ_inj (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i j : Fin 4)
    (y₁ y₂ : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H))) p)
    (heq : deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₂).1) :
    y₁ = y₂ :=
  etale_twisted_scale_inj (openTH_hhuIJ hH i j) (openTH_isUnit_H_Lij H i j) ζ hζ p
    (openTH_iotaIJ hH i j) (projSecToLocAway K (MvPolynomial.X i * (MvPolynomial.X j * H)))
    (openTH_xiIJ H i j)
    (algebraMap (Poly4 K) (Localization.Away (MvPolynomial.X i * (MvPolynomial.X j * H))) (MvPolynomial.X i))
    (openTH_xiIJ_mul H i j)
    (by apply CubicExt.ext <;> simp [openTH_iotaIJ, CubicExt.uElem, CubicExt.ofBase,
          CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2])
    (by apply AlgHom.ext; intro a; apply CubicExt.ext <;> simp [openTH_iotaIJ, CubicExt.ofBase])
    (deRhamMap_projSecToLocAway_XiG_injective K i (MvPolynomial.X j * H)
      (SetLike.mul_mem_graded (mem_P3Grad_X K j) (mem_P3Grad_of_isHomog K hH)) p) y₁ y₂ heq

end OpenPairProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsOpenPairProp.{u} where
  openTH_eIJ_symm_res_eVi := @FptGriffithsSurj.openTH_eIJ_symm_res_eVi.{u}
  openTH_hside := @FptGriffithsSurj.openTH_hside.{u}
  openTH_iotaIJ_inj := @FptGriffithsSurj.openTH_iotaIJ_inj.{u}
