-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_art_kunneth
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:00:14.934704+00:00
-- url     : https://prove2.me/submissions/3c71f78e-333c-4e73-8b89-4656848db904

import Definitions.hex_8e.hex_77.Def_HodgeComputerFPT_GysinBindP3_ArtKunneth
import Theorems.hex_27.hex_8d.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_bridge_avg
import Theorems.hex_d9.hex_51.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_mkh
import Theorems.hex_40.hex_89.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_std_sum

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma ArtSysR1.stdCocycle4P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 7 (S.stdCocycle4P3 P) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed.stdCocycle4P3_closed S P hP
private lemma ArtSysR1.artClassU1xP3_eq_stdCocycle4P3 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      H_dR_equiv sU1xP3 ⟨rectP3Cover⟩ rectP3Cover 7
        ((cechDeRhamComplex sU1xP3 rectP3Cover).mkH 7 (S.stdCocycle4P3 P) (S.stdCocycle4P3_closed P hP)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_bridge_avg.artClassU1xP3_eq_stdCocycle4P3 S P hP
private lemma ArtSysR1.P_mul_detA_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) : (P * S.A.det).IsHomogeneous (4 * S.N - 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_cup43.P_mul_detA_homog S P hP
private lemma ArtSysR1.stdCocycle4P3_eq_sum_cechCup (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let x1 : R1 → (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1) :=
      fun c => r1OneFormCocycle c
    let y2 : (Fin 4 →₀ ℕ) → (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6) :=
      fun e => stdEulerCocycle S.N e
    (S.stdCocycle4P3 P : (cechDeRhamComplex sU1xP3 rectP3Cover).obj (Int.ofNat 7)) =
      ∑ e ∈ (P * S.A.det).support,
        cechCup sU1xP3 rectP3Cover 1 6
          (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
          (P2.f (Int.ofNat 6) (y2 e)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_std_sum.stdCocycle4P3_eq_sum_cechCup S P hP

private lemma mem_boundaries_of_sub_eq_zero {C : KComplex.{0, 0} K} {n : ℤ}
    {x y : C.cycles n} (h : x.1 = y.1) : x - y ∈ C.boundariesInCycles n := by
  have hxy : x = y := Subtype.ext h
  rw [hxy, sub_self]; exact zero_mem _

private lemma KComplex_mkH_sum {L : Type} [CommRing L] {ι : Type*} [DecidableEq ι]
    (C : KComplex.{0, 0} L) (n : ℤ) (s : Finset ι) (F : ι → C.obj n)
    (hF : ∀ e ∈ s, C.d n (F e) = 0) :
    (∑ e ∈ s.attach, C.mkH n (F e.1) (hF e.1 e.2)) =
      C.mkH n (∑ e ∈ s, F e) (by rw [map_sum]; exact Finset.sum_eq_zero hF) := by
  let g : s → C.cycles n := fun e => ⟨F e.1, LinearMap.mem_ker.mpr (hF e.1 e.2)⟩
  change (∑ e ∈ s.attach, Submodule.mkQ (C.boundariesInCycles n) (g e)) =
    Submodule.mkQ (C.boundariesInCycles n)
      ⟨∑ e ∈ s, F e, LinearMap.mem_ker.mpr (by rw [map_sum]; exact Finset.sum_eq_zero hF)⟩
  rw [← map_sum]
  congr 1; apply Subtype.ext
  rw [Submodule.coe_sum]
  exact Finset.sum_attach s F

private lemma cechCup_pullback_closed_1_6 {X Y P : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sP : P ⟶ SpecK}
    (D : KProdData sX sY sP)
    (UX : FinAffineCover X) (UY : FinAffineCover Y) (UP : FinAffineCover P)
    (ρ₁ : Fin UP.m → Fin UX.m) (hρ₁ : ∀ k, UP.open_ k ≤ D.π₁ ⁻¹ᵁ UX.open_ (ρ₁ k))
    (ρ₂ : Fin UP.m → Fin UY.m) (hρ₂ : ∀ k, UP.open_ k ≤ D.π₂ ⁻¹ᵁ UY.open_ (ρ₂ k))
    (x : (cechDeRhamComplex sX UX).obj (Int.ofNat 1))
    (hx : (cechDeRhamComplex sX UX).d (Int.ofNat 1) x = 0)
    (y : (cechDeRhamComplex sY UY).obj (Int.ofNat 6))
    (hy : (cechDeRhamComplex sY UY).d (Int.ofNat 6) y = 0) :
    (cechDeRhamComplex sP UP).d (Int.ofNat 7)
      (cechCup sP UP 1 6
        ((pullbackChainMap D.h₁ UP UX ρ₁ hρ₁).f (Int.ofNat 1) x)
        ((pullbackChainMap D.h₂ UP UY ρ₂ hρ₂).f (Int.ofNat 6) y)) = 0 := by
  let P1 := pullbackChainMap D.h₁ UP UX ρ₁ hρ₁
  let P2 := pullbackChainMap D.h₂ UP UY ρ₂ hρ₂
  let a1 : (cechDeRhamBicomplex sP UP).totObj 1 := P1.f (Int.ofNat 1) x
  let b2 : (cechDeRhamBicomplex sP UP).totObj 6 := P2.f (Int.ofNat 6) y
  have h1d : (cechDeRhamBicomplex sP UP).totD 1 a1 = 0 := by
    have hc := LinearMap.congr_fun (P1.comm (Int.ofNat 1)) x
    change ((cechDeRhamComplex sP UP).d (Int.ofNat 1) ∘ₗ P1.f (Int.ofNat 1)) x = 0
    rw [hc, LinearMap.comp_apply, hx, map_zero]
  have h2d : (cechDeRhamBicomplex sP UP).totD 6 b2 = 0 := by
    have hc := LinearMap.congr_fun (P2.comm (Int.ofNat 6)) y
    change ((cechDeRhamComplex sP UP).d (Int.ofNat 6) ∘ₗ P2.f (Int.ofNat 6)) y = 0
    rw [hc, LinearMap.comp_apply, hy, map_zero]
  change (cechDeRhamBicomplex sP UP).totD (1 + 6) (cechCup sP UP 1 6 a1 b2) = 0
  rw [cechCup_totD, h1d, h2d, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]

private lemma kunnethMap_single_mkH_1_6 {X Y P : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sP : P ⟶ SpecK}
    (D : KProdData sX sY sP)
    (UX : FinAffineCover X) (UY : FinAffineCover Y) (UP : FinAffineCover P)
    (ρ₁ : Fin UP.m → Fin UX.m) (hρ₁ : ∀ k, UP.open_ k ≤ D.π₁ ⁻¹ᵁ UX.open_ (ρ₁ k))
    (ρ₂ : Fin UP.m → Fin UY.m) (hρ₂ : ∀ k, UP.open_ k ≤ D.π₂ ⁻¹ᵁ UY.open_ (ρ₂ k))
    (x : (cechDeRhamComplex sX UX).obj (Int.ofNat 1))
    (hx : (cechDeRhamComplex sX UX).d (Int.ofNat 1) x = 0)
    (y : (cechDeRhamComplex sY UY).obj (Int.ofNat 6))
    (hy : (cechDeRhamComplex sY UY).d (Int.ofNat 6) y = 0) :
    H_dR_kunnethMap D ⟨UX⟩ ⟨UY⟩ ⟨UP⟩ (1 + 6)
      (HdRTensor.single sX ⟨UX⟩ sY ⟨UY⟩ 1 6
        (H_dR_equiv sX ⟨UX⟩ UX (Int.ofNat 1) ((cechDeRhamComplex sX UX).mkH (Int.ofNat 1) x hx) ⊗ₜ[K]
          H_dR_equiv sY ⟨UY⟩ UY (Int.ofNat 6) ((cechDeRhamComplex sY UY).mkH (Int.ofNat 6) y hy))) =
      H_dR_equiv sP ⟨UP⟩ UP 7
        ((cechDeRhamComplex sP UP).mkH 7
          (cechCup sP UP 1 6
            ((pullbackChainMap D.h₁ UP UX ρ₁ hρ₁).f (Int.ofNat 1) x)
            ((pullbackChainMap D.h₂ UP UY ρ₂ hρ₂).f (Int.ofNat 6) y))
          (cechCup_pullback_closed_1_6 D UX UY UP ρ₁ hρ₁ ρ₂ hρ₂ x hx y hy)) := by
  rw [H_dR_kunnethMap_single_tmul, H_dR_cup_eq_cechCupH sP ⟨UP⟩ UP 1 6,
    H_dR_pullback_eq_pullbackChainMap D.h₁ ⟨UP⟩ ⟨UX⟩ UP UX ρ₁ hρ₁ (Int.ofNat 1),
    H_dR_pullback_eq_pullbackChainMap D.h₂ ⟨UP⟩ ⟨UY⟩ UP UY ρ₂ hρ₂ (Int.ofNat 6)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change H_dR_equiv sP ⟨UP⟩ UP (Int.ofNat (1 + 6))
      (cechCupH sP UP 1 6
        ((pullbackChainMap D.h₁ UP UX ρ₁ hρ₁).mapH (Int.ofNat 1)
          ((cechDeRhamComplex sX UX).mkH (Int.ofNat 1) x hx))
        ((pullbackChainMap D.h₂ UP UY ρ₂ hρ₂).mapH (Int.ofNat 6)
          ((cechDeRhamComplex sY UY).mkH (Int.ofNat 6) y hy))) = _
  rw [KChainMap.mapH_mkH, KChainMap.mapH_mkH]
  exact congrArg (H_dR_equiv sP ⟨UP⟩ UP (Int.ofNat (1 + 6)))
    (cechCupH_mkH sP UP 1 6 _ _ _ _)

private lemma H_dR_equiv_mkH_eq_sum_kunneth_1_6 {X Y P : Scheme.{0}}
    [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sP : P ⟶ SpecK}
    (D : KProdData sX sY sP)
    (UX : FinAffineCover X) (UY : FinAffineCover Y) (UP : FinAffineCover P)
    (ρ₁ : Fin UP.m → Fin UX.m) (hρ₁ : ∀ k, UP.open_ k ≤ D.π₁ ⁻¹ᵁ UX.open_ (ρ₁ k))
    (ρ₂ : Fin UP.m → Fin UY.m) (hρ₂ : ∀ k, UP.open_ k ≤ D.π₂ ⁻¹ᵁ UY.open_ (ρ₂ k))
    (P1 : KChainMap (cechDeRhamComplex sX UX) (cechDeRhamComplex sP UP))
    (hP1 : P1 = pullbackChainMap D.h₁ UP UX ρ₁ hρ₁)
    (P2 : KChainMap (cechDeRhamComplex sY UY) (cechDeRhamComplex sP UP))
    (hP2 : P2 = pullbackChainMap D.h₂ UP UY ρ₂ hρ₂)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (z : (cechDeRhamBicomplex sP UP).totObj 7)
    (hz : (cechDeRhamBicomplex sP UP).totD 7 z = 0)
    (x : ι → (cechDeRhamComplex sX UX).obj (Int.ofNat 1))
    (hx : ∀ e ∈ s, (cechDeRhamComplex sX UX).d (Int.ofNat 1) (x e) = 0)
    (y : ι → (cechDeRhamComplex sY UY).obj (Int.ofNat 6))
    (hy : ∀ e ∈ s, (cechDeRhamComplex sY UY).d (Int.ofNat 6) (y e) = 0)
    (u : {e // e ∈ s} → H_dR sX ⟨UX⟩ 1)
    (hu : ∀ e, u e = H_dR_equiv sX ⟨UX⟩ UX (Int.ofNat 1) ((cechDeRhamComplex sX UX).mkH (Int.ofNat 1) (x e.1) (hx e.1 e.2)))
    (v : {e // e ∈ s} → H_dR sY ⟨UY⟩ 6)
    (hv : ∀ e, v e = H_dR_equiv sY ⟨UY⟩ UY (Int.ofNat 6) ((cechDeRhamComplex sY UY).mkH (Int.ofNat 6) (y e.1) (hy e.1 e.2)))
    (hcochain : (z : (cechDeRhamComplex sP UP).obj (Int.ofNat 7)) = ∑ e ∈ s, cechCup sP UP 1 6
      (P1.f (Int.ofNat 1) (x e)) (P2.f (Int.ofNat 6) (y e))) :
    H_dR_equiv sP ⟨UP⟩ UP 7 ((cechDeRhamComplex sP UP).mkH 7 z hz) =
      ∑ e ∈ s.attach,
        H_dR_kunnethMap D ⟨UX⟩ ⟨UY⟩ ⟨UP⟩ (1 + 6)
          (HdRTensor.single sX ⟨UX⟩ sY ⟨UY⟩ 1 6 (u e ⊗ₜ[K] v e)) := by
  subst hP1 hP2
  let Fterm : ι → (cechDeRhamComplex sP UP).obj 7 := fun e =>
    cechCup sP UP 1 6
      ((pullbackChainMap D.h₁ UP UX ρ₁ hρ₁).f (Int.ofNat 1) (x e))
      ((pullbackChainMap D.h₂ UP UY ρ₂ hρ₂).f (Int.ofNat 6) (y e))
  have hFterm : ∀ e ∈ s, (cechDeRhamComplex sP UP).d 7 (Fterm e) = 0 := fun e he =>
    cechCup_pullback_closed_1_6 D UX UY UP ρ₁ hρ₁ ρ₂ hρ₂ (x e) (hx e he) (y e) (hy e he)
  have hterm : ∀ e : {e // e ∈ s},
      H_dR_kunnethMap D ⟨UX⟩ ⟨UY⟩ ⟨UP⟩ (1 + 6)
        (HdRTensor.single sX ⟨UX⟩ sY ⟨UY⟩ 1 6 (u e ⊗ₜ[K] v e)) =
      H_dR_equiv sP ⟨UP⟩ UP 7 ((cechDeRhamComplex sP UP).mkH 7 (Fterm e.1) (hFterm e.1 e.2)) := by
    intro e
    rw [hu e, hv e]
    exact kunnethMap_single_mkH_1_6 D UX UY UP ρ₁ hρ₁ ρ₂ hρ₂
      (x e.1) (hx e.1 e.2) (y e.1) (hy e.1 e.2)
  simp_rw [hterm]
  rw [← map_sum]
  congr 1
  rw [KComplex_mkH_sum (cechDeRhamComplex sP UP) 7 s Fterm hFterm]
  exact (Submodule.Quotient.eq _).mpr (mem_boundaries_of_sub_eq_zero hcochain)

theorem ArtSysR1.artClassU1xP3_eq_sum_kunneth (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    S.artClassU1xP3 P hP =
      ∑ e ∈ (P * S.A.det).support.attach,
        H_dR_kunnethMap prodDataU1xP3 ⟨curveU1Cover1⟩ ⟨p3StdCover⟩ ⟨rectP3Cover⟩ (1 + 6)
          (HdRTensor.single (curveU1.ι ≫ sC) ⟨curveU1Cover1⟩ sP3 ⟨p3StdCover⟩ 1 6
            (r1OneFormClass ((P * S.A.det).coeff e.1) ⊗ₜ[K]
              stdEulerClass S.hN e.1 (by
                have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
                simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))) := by
  let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
    (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
  let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
    (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
  let x1 : R1 → (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1) :=
    fun c => r1OneFormCocycle c
  let y2 : (Fin 4 →₀ ℕ) → (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6) :=
    fun e => stdEulerCocycle S.N e
  have hcochain :
      (S.stdCocycle4P3 P : (cechDeRhamComplex sU1xP3 rectP3Cover).obj (Int.ofNat 7)) =
        ∑ e ∈ (P * S.A.det).support,
          cechCup sU1xP3 rectP3Cover 1 6
            (P1.f (Int.ofNat 1) (x1 ((P * S.A.det).coeff e)))
            (P2.f (Int.ofNat 6) (y2 e)) :=
    S.stdCocycle4P3_eq_sum_cechCup P hP
  rw [S.artClassU1xP3_eq_stdCocycle4P3 P hP]
  exact H_dR_equiv_mkH_eq_sum_kunneth_1_6 prodDataU1xP3 curveU1Cover1 p3StdCover rectP3Cover
    (fun _ => 0) (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    id (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    P1 rfl P2 rfl
    (P * S.A.det).support (S.stdCocycle4P3 P) (S.stdCocycle4P3_closed P hP)
    (fun e => x1 ((P * S.A.det).coeff e))
    (fun e _ => HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_std_sum.r1OneFormCocycle_d1 _)
    y2
    (fun e he => HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_mkh.stdEulerCocycle_d6 S.hN e (by
      have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp he)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))
    (fun e => r1OneFormClass ((P * S.A.det).coeff e.1))
    (fun e => HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_std_sum.r1OneFormClass_eq_mkH1 _)
    (fun e => stdEulerClass S.hN e.1 (by
      have hh := S.P_mul_detA_homog P hP (MvPolynomial.mem_support_iff.mp e.2)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hh))
    (fun e => HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_mkh.stdEulerClass_eq_mkH6 S.hN e.1 _)
    hcochain

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3ArtKunnethBundle where
  artClassU1xP3_eq_sum_kunneth := FptGysinBindP3.ArtSysR1.artClassU1xP3_eq_sum_kunneth
