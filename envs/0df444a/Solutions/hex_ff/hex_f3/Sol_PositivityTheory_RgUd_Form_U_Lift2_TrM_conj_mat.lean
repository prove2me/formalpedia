-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.conj_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:02:11.620147+00:00
-- url     : https://prove2.me/submissions/161da482-3702-44e5-88ef-497fff8a9350

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k]
namespace PositivityTheory.RgUd.Form.U.Lift2.TrM
theorem _root_.solution (N a : ℕ) (B C U : Matrix (Fin N) (Fin N) k) (hBC : B * C = 1)
    (hB : ∀ r l : Fin N, (a ≤ (r : ℕ) ∨ a ≤ (l : ℕ)) → B r l = if r = l then 1 else 0)
    (hC : ∀ r l : Fin N, (a ≤ (r : ℕ) ∨ a ≤ (l : ℕ)) → C r l = if r = l then 1 else 0)
    (h1 : ∀ i j : Fin N, j < i → U i j = 0) (h2 : ∀ i, U i i = 1)
    (h3 : ∀ i j : Fin N, (j : ℕ) < a + 1 → U i j = if i = j then 1 else 0) :
    (∀ i j : Fin N, j < i → (B * U * C) i j = 0) ∧ (∀ i, (B * U * C) i i = 1) ∧
      (∀ i j : Fin N, (j : ℕ) < a + 1 → (B * U * C) i j = if i = j then 1 else 0) ∧
      (∀ i j : Fin N, a ≤ (i : ℕ) → (B * U * C) i j = U i j) := by
  have hXcol : ∀ r c : Fin N, (c : ℕ) < a + 1 → (U - 1) r c = 0 := by
    intro r c hc
    rw [Matrix.sub_apply, h3 r c hc, one_apply, sub_self]
  have hXlow : ∀ r c : Fin N, c ≤ r → (U - 1) r c = 0 := by
    intro r c hcr
    rcases hcr.lt_or_eq with hlt | heq
    · rw [Matrix.sub_apply, h1 r c hlt, one_apply_ne hlt.ne', sub_self]
    · subst heq
      rw [Matrix.sub_apply, h2, one_apply_eq, sub_self]
  have hXC : (U - 1) * C = U - 1 := by
    ext r c
    rw [mul_apply, Finset.sum_eq_single c]
    · by_cases hc : (c : ℕ) < a + 1
      · rw [hXcol r c hc, zero_mul]
      · rw [hC c c (Or.inl (by omega)), if_pos rfl, mul_one]
    · intro j _ hjc
      by_cases hj : (j : ℕ) < a + 1
      · rw [hXcol r j hj, zero_mul]
      · rw [hC j c (Or.inl (by omega)), if_neg hjc, mul_zero]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  have hE : B * U * C = 1 + B * (U - 1) := by
    calc B * U * C = B * (1 + (U - 1)) * C := by rw [add_sub_cancel]
      _ = 1 + B * (U - 1) := by rw [mul_add, mul_one, add_mul, hBC, mul_assoc, hXC]
  have hBXcol : ∀ r c : Fin N, (c : ℕ) < a + 1 → (B * (U - 1)) r c = 0 := by
    intro r c hc
    rw [mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [hXcol l c hc, mul_zero]
  have hBXrow : ∀ r c : Fin N, a ≤ (r : ℕ) → (B * (U - 1)) r c = (U - 1) r c := by
    intro r c hr
    rw [mul_apply, Finset.sum_eq_single r]
    · rw [hB r r (Or.inl hr), if_pos rfl, one_mul]
    · intro l _ hl
      rw [hB r l (Or.inl hr), if_neg (Ne.symm hl), zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ r) hn
  rw [hE]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hj => ?_, fun i j hi => ?_⟩
  · rw [Matrix.add_apply, one_apply_ne hij.ne']
    by_cases hj : (j : ℕ) < a + 1
    · rw [hBXcol i j hj, add_zero]
    · have hij' : (j : ℕ) < i := hij
      rw [hBXrow i j (by omega), hXlow i j hij.le, add_zero]
  · rw [Matrix.add_apply, one_apply_eq]
    by_cases hi : (i : ℕ) < a + 1
    · rw [hBXcol i i hi, add_zero]
    · rw [hBXrow i i (by omega), hXlow i i le_rfl, add_zero]
  · rw [Matrix.add_apply, hBXcol i j hj, add_zero, one_apply]
  · rw [Matrix.add_apply, hBXrow i j hi, Matrix.sub_apply, add_sub_cancel]
end PositivityTheory.RgUd.Form.U.Lift2.TrM
