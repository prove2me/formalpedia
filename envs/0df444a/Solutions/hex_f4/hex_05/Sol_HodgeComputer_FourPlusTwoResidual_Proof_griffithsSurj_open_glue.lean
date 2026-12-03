-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_glue
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:59:55.431165+00:00
-- url     : https://prove2.me/submissions/81cfed5d-b6c3-48cc-b5f5-c6dde55f751e

import Definitions.hex_73.hex_0b.Def_HodgeComputerFPT_GriffithsSurj_OpenPairHelper
import Theorems.hex_cc.hex_f9.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_pair
import Theorems.hex_c1.hex_ab.Thm_HodgeComputer_FourPlusTwoResidual_Proof_griffithsSurj_open_cocycle

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section OpenGlueProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

private lemma openTH_hres_eig_comm_deck (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K) (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    (((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom))).comp
        (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp
        ((openTH_eIJ hH β).symm.toAlgHom.comp ((secRes (sT K H hH) hle).comp (openTH_eVi hH r).toAlgHom)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_cocycle.{u}.openTH_hres_eig_comm_deck hH ζ hζ β r q hq hmul hle

private lemma openTH_hside (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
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
       Submodule.smul_mem _ _ (deRhamMap _ p _).2⟩ :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_pair.{u}.openTH_hside hH ζ hζ p α β r q hq hmul hle

private lemma openTH_iotaIJ_inj (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (i j : Fin 4)
    (y₁ y₂ : deRhamModule K (ProjSecAway (p3ZeroEquiv K) (MvPolynomial.X i * (MvPolynomial.X j * H))) p)
    (heq : deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaIJ hH i j) p (etale_twisted_equiv (openTH_hhuIJ hH i j) ζ hζ p y₂).1) :
    y₁ = y₂ :=
  HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_open_pair.{u}.openTH_iotaIJ_inj hH ζ hζ p i j y₁ y₂ heq

private lemma openTH_hres_eig (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (β : Fin 2 → Fin 4) (r : Fin 4) (q : Poly4 K)
    (hq : q ∈ P3Grad K 1)
    (hmul : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X r * H) * q)
    (hle : opensInter (openTH_V hH) β ≤ openTH_V hH r) :
    deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
      (deRhamSecRes (sT K H hH) hle p (openTH_omegaLoc hH ζ hζ p α r)) ∈
      eigenSubmodule (deRhamComplex K (CubicExt (hInAway K H hH (β 0) (MvPolynomial.X (β 1) * H)
        (SetLike.mul_mem_graded (mem_P3Grad_X K (β 1)) (mem_P3Grad_of_isHomog K hH)))))
        (deckDeRhamChain ζ hζ) ζ (Int.ofNat p) :=
  let z := etale_twisted_equiv (openTH_hhu hH r) ζ hζ p (deRhamMap (openTH_rho hH r) p α.1.1)
  deRhamMap_comp3_mem_eigenSubmodule (openTH_eIJ hH β).symm.toAlgHom (secRes (sT K H hH) hle)
    (openTH_eVi hH r).toAlgHom (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom
    (openTH_hres_eig_comm_deck hH ζ hζ β r q hq hmul hle) ζ p z.1 z.2

private lemma openTH_glue_pair_eq (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) (β : Fin 2 → Fin 4) :
    deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 1) p (openTH_omegaLoc hH ζ hζ p α (β 1)) =
      deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α (β 0)) := by
  apply deRhamMap_algEquiv_injective (openTH_eIJ hH β).symm p
  have hmul_j : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X (β 1) * H) * MvPolynomial.X (β 0) := by ring
  have hmul_i : MvPolynomial.X (β 0) * (MvPolynomial.X (β 1) * H) = (MvPolynomial.X (β 0) * H) * MvPolynomial.X (β 1) := by ring
  obtain ⟨y₁, hy₁⟩ := (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p).surjective
    ⟨_, openTH_hres_eig hH ζ hζ p α β (β 1) (MvPolynomial.X (β 0)) (mem_P3Grad_X K (β 0)) hmul_j
      (opensInter_le (openTH_V hH) β 1)⟩
  obtain ⟨y₂, hy₂⟩ := (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p).surjective
    ⟨_, openTH_hres_eig hH ζ hζ p α β (β 0) (MvPolynomial.X (β 1)) (mem_P3Grad_X K (β 1)) hmul_i
      (opensInter_le (openTH_V hH) β 0)⟩
  have hy1' : deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
      (deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 1) p (openTH_omegaLoc hH ζ hζ p α (β 1))) =
      (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p y₁).1 := (congrArg Subtype.val hy₁).symm
  have hy2' : deRhamMap (openTH_eIJ hH β).symm.toAlgHom p
      (deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α (β 0))) =
      (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p y₂).1 := (congrArg Subtype.val hy₂).symm
  have hside_eq : deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p y₁).1 =
      deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p y₂).1 :=
    (congrArg (deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p) hy1').symm.trans
      ((openTH_hside hH ζ hζ p α β (β 1) (MvPolynomial.X (β 0)) (mem_P3Grad_X K (β 0)) hmul_j
          (opensInter_le (openTH_V hH) β 1)).trans
        ((openTH_hside hH ζ hζ p α β (β 0) (MvPolynomial.X (β 1)) (mem_P3Grad_X K (β 1)) hmul_i
            (opensInter_le (openTH_V hH) β 0)).symm.trans
          (congrArg (deRhamMap (openTH_iotaIJ hH (β 0) (β 1)) p) hy2')))
  have hy12 : y₁ = y₂ := openTH_iotaIJ_inj hH ζ hζ p (β 0) (β 1) y₁ y₂ hside_eq
  exact hy1'.trans ((congrArg (fun y => (etale_twisted_equiv (openTH_hhuIJ hH (β 0) (β 1)) ζ hζ p y).1) hy12).trans hy2'.symm)

omit [CharZero K] in
private lemma cechDiff0_eq_zero_of_pair {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {m : ℕ} (V : Fin m → X.Opens) (p : ℕ) (f : ∀ i : Fin m, deRhamSec sX (V i) p)
    (hpair : ∀ β : Fin 2 → Fin m,
      deRhamSecRes sX (opensInter_le V β (1 : Fin 2)) p (f (β 1)) =
        deRhamSecRes sX (opensInter_le V β (0 : Fin 2)) p (f (β 0))) :
    let c0 : cechObj sX V p 0 := fun β => deRhamSecRes sX (opensInter_le V β 0) p (f (β 0))
    cechDiff sX V p 0 c0 = 0 := by
  intro c0
  funext β
  change ∑ k : Fin 2, (-1 : ℤ) ^ k.1 • deRhamSecRes sX (opensInter_le_face V β k) p
    (c0 (β ∘ k.succAbove)) = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, one_zsmul,
    add_neg_eq_zero, c0, deRhamSecRes_comp_apply]
  exact hpair β

lemma openZetaToEulerFun_glue_cocycle (hH : H.IsHomogeneous 6) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (p : ℕ) (α : eulerSub H hH p) :
    let c0 : cechObj (sT K H hH) (openTH_V hH) p 0 := fun β =>
      deRhamSecRes (sT K H hH) (opensInter_le (openTH_V hH) β 0) p (openTH_omegaLoc hH ζ hζ p α (β 0))
    cechDiff (sT K H hH) (openTH_V hH) p 0 c0 = 0 :=
  cechDiff0_eq_zero_of_pair (openTH_V hH) p (openTH_omegaLoc hH ζ hζ p α)
    (openTH_glue_pair_eq hH ζ hζ p α)

end OpenGlueProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsOpenGlueProp.{u} where
  openZetaToEulerFun_glue_cocycle := @FptGriffithsSurj.openZetaToEulerFun_glue_cocycle.{u}
