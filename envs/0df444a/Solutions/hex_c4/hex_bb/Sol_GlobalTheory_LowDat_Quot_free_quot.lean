-- Prove2me | solution 1 for GlobalTheory.LowDat.Quot.free_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T00:02:14.137259+00:00
-- url     : https://prove2.me/submissions/5020f1f7-725e-4109-889f-167531869542

import Mathlib
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltGraded
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankIntEqFinrankRingOfIntegersMul
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PEqQOfNeg
import Definitions.hex_ed.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLowerDatumOfIsotropicSaturated
import Theorems.hex_ef.hex_22.Thm_GlobalTheory_LowDat_Quot_free_of_nsmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
open GlobalTheory GlobalTheory.LowDat GlobalTheory.LowDat.Quot
namespace GlobalTheory.LowDat.Quot
theorem _root_.solution {L : Type} [AddCommGroup L] [Module.Finite ℤ L] (N : Submodule ℤ L)
    (h : ∀ (n : ℕ) (x : L), n ≠ 0 → n • x ∈ N → x ∈ N) : Module.Free ℤ (L ⧸ N) := by
  refine free_of_nsmul fun n z hn hz => ?_
  obtain ⟨x, rfl⟩ := N.mkQ_surjective z
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h n x hn hz
end GlobalTheory.LowDat.Quot
