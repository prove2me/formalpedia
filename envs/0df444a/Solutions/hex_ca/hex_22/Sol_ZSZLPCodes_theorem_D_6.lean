-- Prove2me | solution 1 for ZSZLPCodes.theorem_D_6
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:15:15.945898+00:00
-- url     : https://prove2.me/submissions/7d8fcfbe-a904-4d69-8c0b-2109aaa3b48e

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode

open ZSZLPCodes

namespace P2M_ca2231be

open Matrix

variable {G : Type*} [Group G]

/-- Coefficients of the antipode: `p̄_g = p_{g⁻¹}`. -/
lemma coeff_antipode (p : GA G) (g : G) : (antipode p).coeff g = p.coeff g⁻¹ := by
  unfold antipode MonoidAlgebra.mapDomain
  rw [MonoidAlgebra.coeff_ofCoeff]
  conv_lhs => rw [← inv_inv g]
  exact Finsupp.mapDomain_apply inv_injective _ _

lemma z2_add_self (t : ZMod 2) : t + t = 0 := by
  fin_cases t <;> rfl

/-- The weight-3 vector `λ = (1, 0, 0, 1, 1)`. -/
noncomputable def lam : Fin 5 × G → ZMod 2 :=
  blockVec ![MonoidAlgebra.single (1 : G) (1 : ZMod 2), 0, 0,
    MonoidAlgebra.single 1 1, MonoidAlgebra.single 1 1]

lemma lam_eq [DecidableEq G] :
    (lam : Fin 5 × G → ZMod 2) =
      Pi.single (0, 1) 1 + Pi.single (3, 1) 1 + Pi.single (4, 1) 1 := by
  funext ⟨k, x⟩
  fin_cases k <;>
    simp [lam, blockVec, Pi.single_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      eq_comm]

variable [Fintype G]

lemma dot_lam (w : Fin 5 × G → ZMod 2) : w ⬝ᵥ lam = w (0, 1) + w (3, 1) + w (4, 1) := by
  classical
  rw [lam_eq, dotProduct_add, dotProduct_add, dotProduct_single, dotProduct_single,
    dotProduct_single]
  simp

lemma mulVec_lam {m : Type*} (M : Matrix m (Fin 5 × G) (ZMod 2)) (r : m) :
    (M *ᵥ lam) r = M r (0, 1) + M r (3, 1) + M r (4, 1) := dot_lam (M r)

lemma lam_self : (lam : Fin 5 × G → ZMod 2) ⬝ᵥ lam = 1 := by
  rw [dot_lam]
  simp [lam, blockVec]
  decide

lemma HZ_lam (a b : GA G) : lpHZ a b (antipode a) (antipode b) *ᵥ lam = 0 := by
  funext ⟨i, g⟩
  rw [mulVec_lam]
  fin_cases i
  · simp [lpHZ, fiveBlockHZ, leftReg, rightReg, coeff_antipode, z2_add_self]
  · simp [lpHZ, fiveBlockHZ, leftReg, rightReg, coeff_antipode, z2_add_self]

lemma HX_lam (a b : GA G) : lpHX a b (antipode a) (antipode b) *ᵥ lam = 0 := by
  funext ⟨i, g⟩
  rw [mulVec_lam]
  fin_cases i
  · simp [lpHX, fiveBlockHX, leftReg, rightReg, coeff_antipode, z2_add_self]
  · simp [lpHX, fiveBlockHX, leftReg, rightReg, coeff_antipode, z2_add_self]

lemma not_mem_rowSpace {m : Type*} (H : Matrix m (Fin 5 × G) (ZMod 2)) (hH : H *ᵥ lam = 0) :
    lam ∉ rowSpace H := by
  intro hmem
  have key : ∀ v ∈ rowSpace H, v ⬝ᵥ lam = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact congrFun hH r
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  have h1 := key lam hmem
  rw [lam_self] at h1
  exact one_ne_zero h1

lemma hamming_lam : hammingNorm (lam : Fin 5 × G → ZMod 2) = 3 := by
  classical
  unfold hammingNorm
  rw [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_five]
  simp [lam, blockVec, MonoidAlgebra.coeff_single, Finsupp.single_apply]

end P2M_ca2231be

theorem solution {G : Type*} [Group G] [Fintype G] (a b : GA G) :
    hammingNorm (blockVec ![MonoidAlgebra.single (1 : G) (1 : ZMod 2), 0, 0,
        MonoidAlgebra.single 1 1, MonoidAlgebra.single 1 1]) = 3 ∧
      IsXLogical (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b))
        (blockVec ![MonoidAlgebra.single 1 1, 0, 0, MonoidAlgebra.single 1 1,
          MonoidAlgebra.single 1 1]) ∧
      IsZLogical (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b))
        (blockVec ![MonoidAlgebra.single 1 1, 0, 0, MonoidAlgebra.single 1 1,
          MonoidAlgebra.single 1 1]) ∧
      xDistance (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b)) ≤ 3 ∧
      zDistance (lpHX a b (antipode a) (antipode b)) (lpHZ a b (antipode a) (antipode b)) ≤ 3 := by
  have hX := P2M_ca2231be.HX_lam a b
  have hZ := P2M_ca2231be.HZ_lam a b
  have hXL : IsXLogical (lpHX a b (antipode a) (antipode b))
      (lpHZ a b (antipode a) (antipode b)) P2M_ca2231be.lam :=
    ⟨hZ, P2M_ca2231be.not_mem_rowSpace _ hX⟩
  have hZL : IsZLogical (lpHX a b (antipode a) (antipode b))
      (lpHZ a b (antipode a) (antipode b)) P2M_ca2231be.lam :=
    ⟨hX, P2M_ca2231be.not_mem_rowSpace _ hZ⟩
  have hw := P2M_ca2231be.hamming_lam (G := G)
  refine ⟨hw, hXL, hZL, ?_, ?_⟩
  · unfold xDistance
    refine iInf_le_of_le P2M_ca2231be.lam (iInf_le_of_le hXL ?_)
    rw [hw]
    rfl
  · unfold zDistance
    refine iInf_le_of_le P2M_ca2231be.lam (iInf_le_of_le hZL ?_)
    rw [hw]
    rfl
