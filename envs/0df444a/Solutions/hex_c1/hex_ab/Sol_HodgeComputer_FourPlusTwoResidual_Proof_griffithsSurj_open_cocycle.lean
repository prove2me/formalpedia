-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:57:50.995401+00:00
-- url     : https://prove2.me/submissions/11d5a2a7-02b0-4c97-85f2-b5574da19f55

import Definitions.hex_73.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_OpenPairHelper
import Theorems.hex_cc.hex_f9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_pair

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenCocycleProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma openTH_eIJ_symm_res_eVi (hH : H.IsHomogeneous 6) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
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
          (tkAwayXiGEquivCubicExt K H hH r H hH6 x)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_pair.{u}.openTH_eIJ_symm_res_eVi hH β r q hq hmul hle x

private lemma tkAwayXiGEquivCubicExt_deckAut' (hH : H.IsHomogeneous 6) (i : Fin 4) {e : ℕ}
    (G : Poly4 K) (hG : G ∈ P3Grad K e) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : CubicExt (A := ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (hInAway K H hH i G hG)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    awayEquivOfEq (𝒜 := cyclicGrading K H) (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i * G)).symm
      (tkAwayXiGEquivCubicExt K H hH i G hG (CubicExt.deckAut ζ (zeta_cube hζ) x)) =
    projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
      (omegaGraded_zeroEquiv K H ζ hζ)
      (ofBaseGraded K H (MvPolynomial.X i * G))
      (tkAwayXiGEquivCubicExt K H hH i G hG x) :=
  tkAwayXiGEquivCubicExt_deckAut K H hH i G hG ζ hζ x

lemma openTH_hres_eig_comm_deck (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K) (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    (((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom))).comp
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom)) := by
  let _ : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  have hH6 : H ∈ P3Grad K 6 := mem_P3Grad_of_isHomog K hH
  have hGij : MvPolynomial.X (β 1) * H ∈ P3Grad K 7 := SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) hH6
  apply AlgHom.ext; intro x
  change (openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r (CubicExt.deckAut ζ (zeta_cube hζ) x))) =
    CubicExt.deckAut ζ (zeta_cube hζ) ((openTH_eIJ hH β).symm (secRes (sT K H hH) hle (openTH_eVi hH r x)))
  rw [openTH_eIJ_symm_res_eVi hH β r q hq hmul hle, openTH_eIJ_symm_res_eVi hH β r q hq hmul hle]
  apply (tkAwayXiGEquivCubicExt K H hH (β 0) (MvPolynomial.X (β 1) * H) hGij).injective
  rw [AlgEquiv.apply_symm_apply]
  have hfix1 := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X r * H)
  have hfix2 := omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H))
  have hd_eq : ∀ {e : ℕ} (G : Poly4 K) (hG : G ∈ P3Grad K e) (i0 : Fin 4)
      (y : CubicExt (hInAway K H hH i0 G hG)),
      (tkAwayXiGEquivCubicExt K H hH i0 G hG (CubicExt.deckAut ζ (zeta_cube hζ) y)).val =
        HomogeneousLocalization.val ((awayEquivOfEq (𝒜 := cyclicGrading K H)
          (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i0 * G))).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X i0 * G))
            (tkAwayXiGEquivCubicExt K H hH i0 G hG y))) := by
    intro e G hG i0 y
    have h := tkAwayXiGEquivCubicExt_deckAut' hH i0 G hG ζ hζ y
    have hinv : ∀ {a b : CubicExt H} (hab : a = b) (w : HomogeneousLocalization.Away (cyclicGrading K H) b),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm w) = w := by
      intro a b hab; subst hab; intro w; rfl
    have h2 := congrArg (fun u => ((awayEquivOfEq (𝒜 := cyclicGrading K H)
      (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i0 * G))).toRingHom u).val) h
    exact (congrArg HomogeneousLocalization.val
      (hinv (omegaGraded_ofBaseGraded K H ζ hζ (MvPolynomial.X i0 * G)) _)).symm.trans h2
  apply HomogeneousLocalization.val_injective
  rw [hd_eq (MvPolynomial.X (β 1) * H) hGij (β 0), AlgEquiv.apply_symm_apply]
  have hval_mk : ∀ (u : ProjSecAway (tkZeroEquiv K H) (ofBaseGraded K H (MvPolynomial.X r * H))),
      (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix1).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X r * H)) u))).val =
      ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix2).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H)))
          (projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul) u))).val := by
    intro u
    obtain ⟨n, y, hy, rfl⟩ := u.mk_surjective (cyclicGrading K H)
      ((ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6))
    have hcast : ∀ {a b : CubicExt H} (hab : a = b) {d : ℕ} (ha : a ∈ cyclicGrading K H d)
        (hb : b ∈ cyclicGrading K H d) (k : ℕ) (w : CubicExt H) (hw : w ∈ cyclicGrading K H (k • d)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) ha k w hw) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) hb k w hw := by
      intro a b hab; subst hab; intro _ _ _ _ _ _; rfl
    have hXrH_mem : ofBaseGraded K H (MvPolynomial.X r * H) ∈ cyclicGrading K H (1 + 6) :=
      (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K r) hH6)
    have hXijH_mem : ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H)) ∈ cyclicGrading K H (1 + 7) :=
      (ofBaseGraded K H).map_mem (SetLike.mul_mem_graded (mem_P3Grad_X K (β 0)) hGij)
    have hp1 : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X r * H))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hXrH_mem n y hy) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((omegaGraded K H ζ hζ).map_mem hXrH_mem) n
          (omegaGraded K H ζ hζ y) ((omegaGraded K H ζ hζ).map_mem hy) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    have hyq_mem : y * ofBaseGraded K H q ^ n ∈ cyclicGrading K H (n • (1 + 7)) := by
      have h1 := SetLike.mul_mem_graded hy (SetLike.pow_mem_graded n ((ofBaseGraded K H).map_mem hq))
      have hdeg : n • (1 + 6) + n • 1 = n • (1 + 7) := by simp only [smul_eq_mul]; omega
      rwa [hdeg] at h1
    have ha1 : projAwayMapAlg (tkZeroEquiv K H) ((ofBaseGraded K H).map_mem hq) (ofBaseGraded_mul_eq _ _ _ hmul)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hXrH_mem n y hy) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) hXijH_mem n (y * ofBaseGraded K H q ^ n) hyq_mem := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapAlg, HomogeneousLocalization.Away.val_mk]; rfl
    have hp2 : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H)))
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hXijH_mem n (y * ofBaseGraded K H q ^ n) hyq_mem) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((omegaGraded K H ζ hζ).map_mem hXijH_mem) n
          (omegaGraded K H ζ hζ (y * ofBaseGraded K H q ^ n)) ((omegaGraded K H ζ hζ).map_mem hyq_mem) := by
      apply HomogeneousLocalization.val_injective; rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hp1, hcast hfix1 ((omegaGraded K H ζ hζ).map_mem hXrH_mem) hXrH_mem,
        val_projAwayMapAlg, ha1, hp2, hcast hfix2 ((omegaGraded K H ζ hζ).map_mem hXijH_mem) hXijH_mem,
        HomogeneousLocalization.Away.val_mk]
    have hnum : omegaGraded K H ζ hζ y * ofBaseGraded K H q ^ n =
        omegaGraded K H ζ hζ (y * ofBaseGraded K H q ^ n) := by
      rw [map_mul, map_pow, omegaGraded_ofBaseGraded]
    exact congrArg (fun num => Localization.mk num _) hnum
  have hlhs_eq : tkAwayXiGEquivCubicExt K H hH r H hH6 (CubicExt.deckAut ζ (zeta_cube hζ) x) =
      (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix1).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H (MvPolynomial.X r * H))
          (tkAwayXiGEquivCubicExt K H hH r H hH6 x)) := by
    apply HomogeneousLocalization.val_injective; exact hd_eq H hH6 r x
  rw [hlhs_eq, hval_mk]

end OpenCocycleProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsOpenCocycleProp.{u} where
  openTH_hres_eig_comm_deck := @FptGriffithsSurj.openTH_hres_eig_comm_deck.{u}
