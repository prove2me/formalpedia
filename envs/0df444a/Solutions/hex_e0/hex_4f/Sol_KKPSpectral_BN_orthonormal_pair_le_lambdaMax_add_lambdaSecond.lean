-- Prove2me | solution 1 for KKPSpectral.BN.orthonormal_pair_le_lambdaMax_add_lambdaSecond
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:07.924367+00:00
-- url     : https://prove2.me/submissions/9c69bc4f-f759-46d1-a412-d99b8a9af155

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Theorems.hex_77.hex_28.Thm_KKPSpectral_BN_eigenvectorBasis_dotProduct_self
public import Theorems.hex_cd.hex_e2.Thm_KKPSpectral_BN_parseval_eigenvectorBasis
public import Theorems.hex_5c.hex_0b.Thm_KKPSpectral_BN_isHermitian_quadratic
public import Theorems.hex_f0.hex_8a.Thm_KKPSpectral_BN_bessel_two
public import Theorems.hex_bf.hex_c9.Thm_KKPSpectral_BN_sum_antitone_le_two_largest
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution [Nontrivial n]
    (hB : B.IsHermitian) {u v : n → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 0) :
    u ⬝ᵥ B *ᵥ u + v ⬝ᵥ B *ᵥ v ≤ lambdaMax hB + lambdaSecond hB := by
  rw [isHermitian_quadratic hB, isHermitian_quadratic hB, ← sum_add_distrib]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let p : n → ℝ := fun k ↦
    ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ u) ^ 2 +
      ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ v) ^ 2
  have hterm (k : n) :
      hB.eigenvalues k * ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ u) ^ 2 +
          hB.eigenvalues k * ((hB.eigenvectorBasis k : n → ℝ) ⬝ᵥ v) ^ 2 =
        hB.eigenvalues k * p k := by
    simp [p]
    ring
  simp_rw [hterm]
  let q : Fin (Fintype.card n) → ℝ := fun i ↦ p (e i)
  have hsumq : ∑ i, q i = 2 := by
    have hre := Fintype.sum_equiv e (fun i => p (e i)) p (fun _ => rfl)
    have hu' := parseval_eigenvectorBasis hB u
    have hv' := parseval_eigenvectorBasis hB v
    have hsump : ∑ k, p k = 2 := by
      simp only [p, sum_add_distrib]
      rw [hu', hv', hu, hv]
      norm_num
    simpa [q] using hre.trans hsump
  have hq0 (i : Fin (Fintype.card n)) : 0 ≤ q i :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hq1 (i : Fin (Fintype.card n)) : q i ≤ 1 := by
    have := bessel_two hu hv huv (x := (hB.eigenvectorBasis (e i) : n → ℝ))
    simpa [q, p, eigenvectorBasis_dotProduct_self hB, dotProduct_comm] using this
  have hreindex :
      ∑ k, hB.eigenvalues k * p k = ∑ i, hB.eigenvalues₀ i * q i := by
    have := Fintype.sum_equiv e
      (fun i ↦ hB.eigenvalues (e i) * p (e i))
      (fun k ↦ hB.eigenvalues k * p k) (fun _ ↦ rfl)
    refine this.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp [q, IsHermitian.eigenvalues, e]
  rw [hreindex]
  have htwo : 2 ≤ Fintype.card n := Nat.succ_le_of_lt Fintype.one_lt_card
  have hbound :=
    sum_antitone_le_two_largest htwo hB.eigenvalues₀ q hB.eigenvalues₀_antitone
      hq0 hq1 hsumq
  simpa [lambdaMax, lambdaSecond, eigs₀] using hbound
end BN
