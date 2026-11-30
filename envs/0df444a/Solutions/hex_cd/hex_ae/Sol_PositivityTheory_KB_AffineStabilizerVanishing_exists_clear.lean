-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.exists_clear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:23:13.972129+00:00
-- url     : https://prove2.me/submissions/e084409b-42ab-47ed-ade1-e64f425af20e

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {R : Type} [CommRing R]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (I : Ideal R) (hI : I.IsMaximal) (v : Fin n → R)
    (a : Fin n) (ha : v a ∉ I) :
    ∃ c' : GL (Fin n) R, ∀ i : Fin n, (i : ℕ) ≠ 0 → ((c' : Matrix (Fin n) (Fin n) R) *ᵥ v) i ∈ I := by
  let z : Fin n := ⟨0, hn⟩
  let σ : Equiv.Perm (Fin n) := Equiv.swap z a
  let W : Fin n → R := v ∘ σ
  have hW : W z ∉ I := by simpa [W, σ] using ha
  obtain ⟨s, t, ht, hst⟩ := hI.exists_inv hW
  let Nm : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => if (j : ℕ) = 0 ∧ (i : ℕ) ≠ 0 then s * W i else 0
  have hNN : Nm * Nm = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Nm, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    split_ifs with h1 h2 <;> first | simp | exact absurd h1.1 h2.2
  let U : Matrix (Fin n) (Fin n) R := 1 - Nm
  have hU : U * (1 + Nm) = 1 := by
    simp only [U, sub_mul, one_mul, mul_add, mul_one, hNN, add_zero]
    abel
  let M : Matrix (Fin n) (Fin n) R := U * σ.permMatrix R
  have hM : IsUnit M.det := by
    rw [Matrix.det_mul, Matrix.det_permutation]
    refine (Matrix.isUnit_det_of_right_inverse hU).mul ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine ⟨⟨M, M⁻¹, Matrix.mul_nonsing_inv M hM, Matrix.nonsing_inv_mul M hM⟩, fun i hi => ?_⟩
  show (M *ᵥ v) i ∈ I
  have e : M *ᵥ v = U *ᵥ W := by
    rw [← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  rw [e]
  have e3 : (Nm *ᵥ W) i = s * W i * W z := by
    simp only [Matrix.mulVec, dotProduct, Nm, Matrix.of_apply]
    rw [Finset.sum_eq_single z]
    · simp [z, hi]
    · intro b _ hb
      rw [if_neg, zero_mul]
      exact fun h => hb (Fin.ext h.1)
    · simp
  have e2 : (U *ᵥ W) i = W i * t := by
    rw [show U = 1 - Nm from rfl, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, e3,
      show t = 1 - s * W z by rw [← hst]; ring]
    ring
  rw [e2]
  exact I.mul_mem_left _ ht
end PositivityTheory.KB.AffineStabilizerVanishing
