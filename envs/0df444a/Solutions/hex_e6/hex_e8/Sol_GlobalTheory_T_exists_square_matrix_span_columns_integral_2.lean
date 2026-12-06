-- Prove2me | solution 2 for GlobalTheory.T.exists_square_matrix_span_columns_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:47.322006+00:00
-- url     : https://prove2.me/submissions/b3e81192-291b-4348-a234-b67cd78bb54b

import Mathlib
import Definitions.hex_5e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSquareMatrixSpanColumnsIntegral
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_04.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSquareMatrixSpanColumnsIntegralStatement
import Theorems.hex_bf.hex_51.Thm_GlobalTheory_Hk3_HoweG_exists_square_span_cols


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    (M : Matrix (Fin n) ι L), ∃ b : Matrix (Fin n) (Fin n) L, ∀ v : Fin n → L,
      (∃ u : ι → L, (∀ i, u i ∈ Formalism.UG.intL L) ∧ v = M *ᵥ u) ↔ ∃ t : Fin n → L, (∀ i, t i ∈ Formalism.UG.intL L) ∧ v = b *ᵥ t := by
  first | exact @GlobalTheory.Hk3.HoweG.exists_square_span_cols | exact GlobalTheory.Hk3.HoweG.exists_square_span_cols | (intros; apply GlobalTheory.Hk3.HoweG.exists_square_span_cols <;> assumption)
end _root_.GlobalTheory.T
