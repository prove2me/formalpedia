-- Prove2me | solution 1 for GlobalTheory.ColComplete.cols_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:59.164188+00:00
-- url     : https://prove2.me/submissions/68740b23-0a87-4e93-8ebf-46aca1e07411

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColsComplete
import Theorems.hex_e9.hex_b2.Thm_GlobalTheory_ColComplete_extend_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ColComplete
namespace GlobalTheory.ColComplete
theorem _root_.solution : ∀ (C : Type) [Field C] (N : ℕ) (β : Matrix (Fin N) (Fin N) C),
    β.rank ≤ N ∧ ∃ k k' : Fin N → Fin N,
      (Matrix.of fun i : Fin N => if (i : ℕ) < β.rank then β *ᵥ Pi.single (k i) 1
        else Pi.single (k' i) 1).det ≠ 0 := by
  intro C _ N β
  have hr : β.rank ≤ N := by simpa using β.rank_le_card_width
  refine ⟨hr, ?_⟩
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' C β.col
  haveI : Finite κ := hli.finite
  haveI := Fintype.ofFinite κ
  have hcard : Fintype.card κ = β.rank := by
    rw [β.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  let e : Fin β.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let k : Fin N → Fin N := fun i => if h : (i:ℕ) < β.rank then a (e ⟨i, h⟩) else i
  obtain ⟨g, hg⟩ := extend_std N (N - β.rank) β.rank (by omega)
    (fun i => β *ᵥ Pi.single (k i) 1) (by
      have : (fun i : Fin β.rank => β *ᵥ Pi.single (k (Fin.castLE (by omega) i)) (1:C)) =
          (β.col ∘ a) ∘ e := by
        funext i
        simp [k, Matrix.mulVec_single_one]
      rw [this]
      exact hli.comp e e.injective)
  refine ⟨k, g, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact hg
end GlobalTheory.ColComplete
