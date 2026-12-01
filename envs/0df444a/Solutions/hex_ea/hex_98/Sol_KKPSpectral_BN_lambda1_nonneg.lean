-- Prove2me | solution 1 for KKPSpectral.BN.lambda1_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:12.960151+00:00
-- url     : https://prove2.me/submissions/03066e26-54b4-4980-9372-64cd9320403f

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution [Nonempty V] : 0 ≤ lambda1 G := by
  let hA := G.isHermitian_adjMatrix ℝ
  have hsum : ∑ i, hA.eigenvalues i = 0 := by
    have htr : (G.adjMatrix ℝ).trace = ∑ i, (hA.eigenvalues i : ℝ) :=
      hA.trace_eq_sum_eigenvalues
    have hz : (G.adjMatrix ℝ).trace = 0 := G.trace_adjMatrix ℝ
    simpa [hz] using htr.symm
  have hle : ∀ i : V, hA.eigenvalues i ≤ lambda1 G := fun i => by
    simpa [lambda1, adjacencyEigenvalues₀, IsHermitian.eigenvalues] using
      hA.eigenvalues₀_antitone (Fin.zero_le _)
  have hbound : ∑ i, hA.eigenvalues i ≤ ∑ _i : V, lambda1 G :=
    Finset.sum_le_sum fun i _ => hle i
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hbound
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (mul_nonneg_iff_of_pos_left hn).1 hbound
end BN
