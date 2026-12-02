-- Prove2me | Theorems.hex_21.hex_fb.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_upperTriangular_trace
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_upperTriangular_trace
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T15:59:27.234147+00:00
-- url     : https://prove2.me/theorems/21fb3e7c-835e-5365-8062-84039a70bf11
-- title:
--   ## 2.2 Nilpotent Power-Quotient & Upper-Triangular Trace Bridge (`laurentTraceRes = algRes`) -/
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_upperTriangular_trace` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_02.hex_52.Def_HodgeComputerFPT_GlobalOneForm_BezoutianAPI

open FptGlobalOneForm

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_upperTriangular_trace
    {L F : Type u} [Field L] [Field F] [Algebra L F] [Algebra (Polynomial L) F]
    [IsScalarTower L (Polynomial L) F] [IsFractionRing (Polynomial L) F]
    {f : Fin 4 → MvPolynomial (Fin 4) L}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) L))
    (hA_hom : ∀ i j : Fin 4, (A i j).IsHomogeneous (37 - (![2, 3, 4, 4] : Fin 4 → ℕ) j))
    (hA_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) L) ^ 37 = ∑ j : Fin 4, A i j * f j)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂ H₃ B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) L}
    (hH₂_hom : H₂.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0)
    (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (hB₂₀_hom : B₂₀.IsHomogeneous (m - 2)) (hB₂₁_hom : B₂₁.IsHomogeneous (m - 3))
    (hH₂_eq : H₂ = B₂₀ * f 0 + B₂₁ * f 1)
    (hH₃_hom : H₃.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0)
    (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1)
    (hB₃₀_hom : B₃₀.IsHomogeneous (m - 2)) (hB₃₁_hom : B₃₁.IsHomogeneous (m - 3))
    (hH₃_eq : H₃ = B₃₀ * f 0 + B₃₁ * f 1)
    {testNum : MvPolynomial (Fin 4) L} (htest_hom : testNum.IsHomogeneous 9) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0] H₂
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X] H₃
    let Φ : MvPolynomial (Fin 4) L :=
      (B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A 0 2 * A 1 3 - A 0 3 * A 1 2) * testNum
    ∃ resPoly : Polynomial L,
      algebraMap (Polynomial L) F resPoly = mvMu ![p₂F, p₃F] (dehomF Φ) ∧
      resPoly.coeff 36 = algRes 37 A testNum := by
  sorry
