-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_omega_part
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:00:35.502252+00:00
-- url     : https://prove2.me/submissions/4e8dd2b1-4d94-4f5a-98e5-32cbe4569c36

import Definitions.hex_49.hex_0b.Def_HodgeComputerFPT_GysinBindCup_MainPre

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma KChainMap_totD_apply_zero {L : Type} [CommRing L] {C D : KBicomplex.{0, 0} L}
    (F : KChainMap C.tot D.tot) (n : ℕ) (x : C.totObj n) (hx : C.totD n x = 0) :
    D.totD n (F.f (Int.ofNat n) x) = 0 := by
  let x' : C.tot.obj (Int.ofNat n) := x
  have hcomm := LinearMap.congr_fun (F.comm (Int.ofNat n)) x'
  change (D.tot.d (Int.ofNat n) ∘ₗ F.f (Int.ofNat n)) x' = 0
  rw [hcomm, LinearMap.comp_apply]
  have hx' : C.tot.d (Int.ofNat n) x' = 0 := hx
  rw [hx', map_zero]

private lemma omegaR_class_eq_mkH_dR_three_TK :
    omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth =
      mkH_dR_three (sTH genericH_isHomogeneous) cov16_TK ⟨cov16_TK⟩
        (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
        (omegaR_cochain_closed genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth) :=
  rfl

private lemma pullback_comp_mkH_dR_three {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated) (hZsep : Z.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} {fg : X ⟶ Z} (hfg_eq : f ≫ g = fg)
    (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY) (hfg : fg ≫ sZ = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z))
    (U : FinAffineCover X) (V : FinAffineCover Z)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ fg ⁻¹ᵁ V.open_ (ρ i))
    (x : (cechDeRhamBicomplex sZ V).totObj 3)
    (hx : (cechDeRhamBicomplex sZ V).totD 3 x = 0)
    (w : H_dR sZ hZ 3)
    (hw : w = @mkH_dR_three L _ Z hZsep sZ V hZ x hx)
    (y : (cechDeRhamBicomplex sX U).totObj 3)
    (hy : y = (pullbackChainMap hfg U V ρ hρ).f (Int.ofNat 3) x)
    (hfy : (cechDeRhamBicomplex sX U).totD 3 y = 0) :
    @H_dR_pullback L _ X Y hXsep hYsep sX sY f hf hX hY 3
        (applyPullback hYsep hZsep hg hY hZ 3 w) =
      H_dR_equiv sX hX U 3 ((cechDeRhamComplex sX U).mkH 3 y hfy) := by
  subst hfg_eq; subst hw; subst hy
  rw [applyPullback_eq]
  have hcomp := (LinearMap.congr_fun
    (@H_dR_pullback_comp L _ X Y Z hXsep hYsep hZsep sX sY sZ f g hf hg hX hY hZ 3)
    (@mkH_dR_three L _ Z hZsep sZ V hZ x hx)).symm
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, @H_dR_pullback_eq_pullbackChainMap L _ X Z hXsep hZsep sX sZ (f ≫ g)
    hfg hX hZ U V ρ hρ 3]
  change H_dR_equiv sX hX U 3 ((pullbackChainMap _ U V ρ hρ).mapH 3
      ((H_dR_equiv sZ hZ V 3).symm (H_dR_equiv sZ hZ V 3 ((cechDeRhamComplex sZ V).mkH 3 x hx)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma omega80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 3 omega80 = 0 :=
  KChainMap_totD_apply_zero (pullbackChainMap π₂TH_comp_sTH cov80 cov16_TK ρ80_16 hρ80_16) 3
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_cochain_closed genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)

lemma pullback_omegaR_eq_omega80 :
    H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 3
        ((cechDeRhamComplex sU1xTK cov80).mkH 3 omega80 omega80_closed) := by
  rw [omegaR_TK_eq]
  exact pullback_comp_mkH_dR_three inferInstance inferInstance _
    (rfl : prodDataU1xTK.π₂ ≫ idTK_to_TH = π₂TH)
    prodDataU1xTK.h₂ idTK_to_TH_comp π₂TH_comp_sTH
    ⟨cov24⟩ hTK_cov ⟨cov16_TK⟩ cov80 cov16_TK ρ80_16 hρ80_16
    (omegaR_cochain genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_cochain_closed genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    (omegaR_class genericH_isHomogeneous P4_test_isHomogeneous isUnit_six_cup genericH_smooth)
    omegaR_class_eq_mkH_dR_three_TK
    omega80 rfl omega80_closed

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupMainOmegaBundle where
  omega80_closed := FptGysinBindCup.omega80_closed
  pullback_omegaR_eq_omega80 := FptGysinBindCup.pullback_omegaR_eq_omega80
