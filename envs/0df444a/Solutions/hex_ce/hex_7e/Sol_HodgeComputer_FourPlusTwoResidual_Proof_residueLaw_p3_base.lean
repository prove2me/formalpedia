-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.residueLaw_p3_base
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:23:29.000011+00:00
-- url     : https://prove2.me/submissions/20a2480e-4cc9-4df3-a53e-3145db64b257

import Definitions.hex_f6.hex_c8.Def_HodgeComputerFPT_ResidueLaw_P3Base

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptResidueLaw

universe u

section P3BaseProofs

variable (K : Type u) [Field K] [CharZero K]

omit [CharZero K] in
lemma p3AwayEquivPoly_symm_dehomog (i : Fin 4) {d : ℕ} (P : MvPolynomial (Fin 4) K)
    (hP : P ∈ P3Grad K d) :
    (p3AwayEquivPoly K i).symm (dehomogPoly K i P) =
      ProjSecAway.mk (p3ZeroEquiv K) (mem_P3Grad_X K i) d P
        (by simpa [smul_eq_mul, mul_one] using hP) := by
  have hrhs : p3AwayEquivPoly K i
      (ProjSecAway.mk (p3ZeroEquiv K) (mem_P3Grad_X K i) d P
        (by simpa [smul_eq_mul, mul_one] using hP)) = dehomogPoly K i P := by
    change IsLocalization.Away.lift (MvPolynomial.X i)
        (by rw [show (dehomogPoly K i).toRingHom (MvPolynomial.X i) = 1 from dehomogPoly_X_self K i]; exact isUnit_one)
        (HomogeneousLocalization.Away.mk (P3Grad K) (mem_P3Grad_X K i) d P _).val = dehomogPoly K i P
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
        IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, dehomogPoly_X_self, one_pow, one_mul]
  rw [← hrhs]
  exact (p3AwayEquivPoly K i).symm_apply_apply _

omit [CharZero K] in
/-- `ProjSecAway (p3ZeroEquiv K) (X_i · G)` is `IsLocalization.Away (dehomogPoly K i G)` over `K[t₀,t₁,t₂]`! -/
lemma isLocalization_away_p3XiG (i : Fin 4) {e : ℕ} (G : MvPolynomial (Fin 4) K) (hG : G ∈ P3Grad K e) :
    let f : MvPolynomial (Fin 3) K →ₐ[K] ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G) :=
      (projAwayMapAlg (p3ZeroEquiv K) hG rfl).comp (p3AwayEquivPoly K i).symm.toAlgHom
    letI := f.toRingHom.toAlgebra
    IsLocalization.Away (dehomogPoly K i G) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) := by
  intro f
  let : Algebra (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i))
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
    (HomogeneousLocalization.awayMap (P3Grad K) hG rfl).toAlgebra
  have hloc1 : IsLocalization.Away
      (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) :=
    HomogeneousLocalization.Away.isLocalization_mul (mem_P3Grad_X K i) hG rfl one_ne_zero
  have hg_eq : (p3AwayEquivPoly K i).symm (dehomogPoly K i G) =
      HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG := by
    rw [p3AwayEquivPoly_symm_dehomog K i G hG]
    apply HomogeneousLocalization.val_injective
    simp [ProjSecAway.mk, HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.Away.val_mk]
  let := f.toRingHom.toAlgebra
  have h_alg : ∀ r : MvPolynomial (Fin 3) K,
      algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) r =
        projAwayMapAlg (p3ZeroEquiv K) hG rfl ((p3AwayEquivPoly K i).symm r) := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow, h_alg]
    change IsUnit (HomogeneousLocalization.awayMap (P3Grad K) hG rfl
      ((p3AwayEquivPoly K i).symm (dehomogPoly K i G)) ^ n)
    rw [hg_eq]
    exact (IsLocalization.Away.algebraMap_isUnit
      (S := HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G))
      (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG)).pow n
  · intro z
    let z' : HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G) := z
    have hz_surj := @IsLocalization.surj _ _
      (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 z'
    obtain ⟨⟨a, _, n, rfl⟩, ha⟩ := hz_surj
    let a' : ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i) := a
    refine ⟨⟨p3AwayEquivPoly K i a', ⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    change z * algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) ((dehomogPoly K i G) ^ n) =
      algebraMap (MvPolynomial (Fin 3) K) (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * G)) (p3AwayEquivPoly K i a')
    rw [map_pow, h_alg, h_alg, AlgEquiv.symm_apply_apply]
    change z' * HomogeneousLocalization.awayMap (P3Grad K) hG rfl
        ((p3AwayEquivPoly K i).symm (dehomogPoly K i G)) ^ n =
      HomogeneousLocalization.awayMap (P3Grad K) hG rfl a
    rw [hg_eq]
    rw [map_pow] at ha
    exact ha
  · intro x y hxy
    have hxy' : HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm x) =
        HomogeneousLocalization.awayMap (P3Grad K) hG rfl ((p3AwayEquivPoly K i).symm y) := hxy
    have hex := @IsLocalization.exists_of_eq _ _
      (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem (mem_P3Grad_X K i) hG))
      (HomogeneousLocalization.Away (P3Grad K) (MvPolynomial.X i * G)) _ _ hloc1 _ _ hxy'
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hex
    refine ⟨⟨(dehomogPoly K i G) ^ n, ⟨n, rfl⟩⟩, ?_⟩
    apply (p3AwayEquivPoly K i).symm.injective
    rw [map_mul, map_mul, map_pow, hg_eq]
    exact hn

omit [CharZero K] in
lemma p3StdCover_inter_id_eq :
    (p3StdCover K).inter (p3Id4 K) =
      Proj.basicOpen (P3Grad K) (MvPolynomial.X 0 * x123Poly K) := by
  change (⨅ k : Fin 4, Proj.basicOpen (P3Grad K) (MvPolynomial.X k)) = _
  rw [fin_iInf_succ, fin_iInf_succ, fin_iInf_succ, iInf_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl,
    ← Proj.basicOpen_mul, x123Poly, mul_assoc]

end P3BaseProofs

end FptResidueLaw

end

universe u

theorem solution : FptResidueLaw.ResidueLawP3BaseProp.{u} where
  p3AwayEquivPoly_symm_dehomog := fun K _ _ => FptResidueLaw.p3AwayEquivPoly_symm_dehomog.{u} K
  isLocalization_away_p3XiG := fun K _ _ => FptResidueLaw.isLocalization_away_p3XiG.{u} K
  p3StdCover_inter_id_eq := fun K _ _ => FptResidueLaw.p3StdCover_inter_id_eq.{u} K
