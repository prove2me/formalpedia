-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_mkh
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:46.258391+00:00
-- url     : https://prove2.me/submissions/004afc0c-cf0d-4b7a-9d37-440ddc748ea9

import Definitions.hex_b5.hex_5a.Def_HodgeComputerFPT_GysinBindP3_EulerMkH

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma totD_eq_d_ofNat {X : Scheme.{0}} {sX : X ⟶ SpecK} (U : FinAffineCover X)
    (n : ℕ) (c : (cechDeRhamBicomplex sX U).totObj n)
    (h : (cechDeRhamBicomplex sX U).totD n c = 0) :
    (cechDeRhamComplex sX U).d (Int.ofNat n) (c : (cechDeRhamComplex sX U).obj (Int.ofNat n)) = 0 := h

private lemma H_dR_equiv_mkH_6 {X : Scheme.{0}} [X.IsSeparated] {sX : X ⟶ SpecK}
    {hX1 hX2 : Nonempty (FinAffineCover X)}
    {p1 p2 : RingHomInvPair (RingHom.id K) (RingHom.id K)}
    {q1 q2 : RingHomInvPair (RingHom.id K) (RingHom.id K)}
    (U : FinAffineCover X)
    (c : (cechDeRhamBicomplex sX U).totObj 6)
    (h1 : (cechDeRhamBicomplex sX U).totD 6 c = 0)
    (h2 : (cechDeRhamComplex sX U).d (Int.ofNat 6) (c : (cechDeRhamComplex sX U).obj (Int.ofNat 6)) = 0) :
    @DFunLike.coe
      (@LinearEquiv K K _ _ (RingHom.id K) (RingHom.id K) p1 q1
        ((cechDeRhamComplex sX U).H 6) (H_dR sX hX1 6) _ _ _ _)
      _ _ _
      (H_dR_equiv sX hX1 U 6)
      ((cechDeRhamComplex sX U).mkH 6 c h1) =
    @DFunLike.coe
      (@LinearEquiv K K _ _ (RingHom.id K) (RingHom.id K) p2 q2
        ((cechDeRhamComplex sX U).H (Int.ofNat 6)) (H_dR sX hX2 (Int.ofNat 6)) _ _ _ _)
      _ _ _
      (H_dR_equiv sX hX2 U (Int.ofNat 6))
      ((cechDeRhamComplex sX U).mkH (Int.ofNat 6) (c : (cechDeRhamComplex sX U).obj (Int.ofNat 6)) h2) := by
  cases Subsingleton.elim hX1 hX2
  cases Subsingleton.elim p1 p2
  cases Subsingleton.elim q1 q2
  rfl

theorem stdEulerCocycle_d6 {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    (cechDeRhamComplex sP3 p3StdCover).d (Int.ofNat 6)
      (stdEulerCocycle N e : (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6)) = 0 :=
  totD_eq_d_ofNat p3StdCover 6 (stdEulerCocycle N e) (stdEulerCocycle_closed hN e he)

theorem stdEulerClass_eq_mkH6 {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ) (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    stdEulerClass hN e he = H_dR_equiv sP3 ⟨p3StdCover⟩ p3StdCover (Int.ofNat 6)
      ((cechDeRhamComplex sP3 p3StdCover).mkH (Int.ofNat 6)
        (stdEulerCocycle N e : (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))
        (stdEulerCocycle_d6 hN e he)) := by
  dsimp only [stdEulerClass]
  refine H_dR_equiv_mkH_6 p3StdCover (stdEulerCocycle N e) (stdEulerCocycle_closed hN e he) (stdEulerCocycle_d6 hN e he)

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3EulerMkHBundle where
  stdEulerCocycle_d6 := FptGysinBindP3.stdEulerCocycle_d6
  stdEulerClass_eq_mkH6 := FptGysinBindP3.stdEulerClass_eq_mkH6
