-- Prove2me | solution 1 for GlobalTheory.TupleCone.piece_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:53:14.900829+00:00
-- url     : https://prove2.me/submissions/11dbfdab-7ae6-42ef-bf1b-914ca61d538d

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_22.hex_1c.Thm_GlobalTheory_TupleCone_exists_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}
variable (o t) [IsDedekindDomain o] [CharZero L] [Algebra.EssFiniteType o L] [Finite σ]
namespace GlobalTheory.TupleCone
theorem _root_.solution (n : ℕ) : (piece o t n).FG := by
  obtain ⟨e, -, N, hN, -, -, h⟩ := exists_generators o t
  refine Submodule.FG.of_le (Submodule.fg_biSup _ _ fun c _ => ?_) (h n)
  exact ((Submodule.fg_span (Set.finite_range t)).pow _).mul (hN _)
end GlobalTheory.TupleCone
