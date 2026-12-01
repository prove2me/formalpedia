-- Prove2me | solution 1 for KKPSpectral.BN.bddBelow_rayleighOnSpanPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:38.918162+00:00
-- url     : https://prove2.me/submissions/776fe243-4ef4-4e25-9559-bc464f7aaf74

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
theorem _root_.solution {i j : n} :
    BddBelow (rayleighOnSpanPair A i j) := by
  refine ⟨-∑ a, ∑ b, |A a b|, ?_⟩
  rintro _ ⟨x, -, hx, rfl⟩
  have hx1 : ∀ k, |x k| ≤ 1 := fun k => by
    have : x k ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq hx
    exact (sq_le_one_iff_abs_le_one (a := x k)).1 this
  have habs : |x ⬝ᵥ A *ᵥ x| ≤ ∑ a, ∑ b, |A a b| := by
    rw [dot_mulVec_eq_sum_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, abs_mul]
    calc
      |x a| * |A a b| * |x b| ≤ 1 * |A a b| * 1 := by gcongr <;> apply hx1
      _ = |A a b| := by simp
  exact neg_le_of_abs_le habs
end BN
