-- Prove2me | solution 1 for UpperTheory.V.B5.sum_char_mul_quotientMatrix_eq_charEval_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:03.258444+00:00
-- url     : https://prove2.me/submissions/af1b27f0-7876-442f-8456-7ddf11eee890

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_d2.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_SumCharMulQuotientMatrixEqCharEvalMul
import Theorems.hex_00.hex_40.Thm_UpperTheory_V_B5_InPow_add
import Theorems.hex_7d.hex_1c.Thm_UpperTheory_V_B5_InPow_zero
import Theorems.hex_87.hex_db.Thm_UpperTheory_V_B5_dirOf_unit
import Theorems.hex_d4.hex_48.Thm_UpperTheory_V_B5_ev_single
import Theorems.hex_10.hex_d7.Thm_UpperTheory_V_B5_sum_rep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.B5.dirOf_unit
attribute [local simp] UpperTheory.V.B5.ev_single


section
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
private theorem ev_eq_sum {A : Type} [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] {Γ : Type} [CommGroup Γ] [Fintype Γ]
    (χ : Γ →* Ωˣ) (z : MonoidAlgebra A Γ) :
    ev A χ z = ∑ g, algebraMap A Ω (z.coeff g) * ((χ g : Ωˣ) : Ω) := by
  classical
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_mul, Finset.sum_add_distrib]
  | single g n =>
    rw [ev_single, Finset.sum_eq_single g]
    · simp
    · intro b _ hb
      simp [Finsupp.single_apply, hb, hb.symm]
    · simp
end

set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5
namespace UpperTheory.V.B5
theorem _root_.solution :
    ∀ {A : Type} [CommRing A] {Ω : Type} [Field Ω] [Algebra A Ω] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ∀ (χ : Ch Ω c ε) (z : MonoidAlgebra A Γ) (j : Qc c), ∑ i : Qc c, ((χ.1 (rep i) : Ωˣ) : Ω) * algebraMap A Ω (mat c ε z i j) = ev A χ.1 z * ((χ.1 (rep j) : Ωˣ) : Ω) := by
  intro A _ Ω _ _ Γ _ _ c ε h2 h1 χ z j
  have := Fintype.ofFinite Γ
  have hc : ((χ.1 c : Ωˣ) : Ω) = (ε : Ω) := χ.2
  rw [ev_eq_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight (rep j)⁻¹), sum_rep h2 h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ((χ.1 (rep j) : Ωˣ) : Ω) ≠ 0 := Units.ne_zero _
  simp only [mat, Matrix.of_apply, Equiv.coe_mulRight, map_add, map_mul, map_intCast, mul_assoc, map_inv,
    Units.val_mul, Units.val_inv_eq_inv_val, hc, inv_mul_cancel₀ hj]
  ring
end UpperTheory.V.B5
