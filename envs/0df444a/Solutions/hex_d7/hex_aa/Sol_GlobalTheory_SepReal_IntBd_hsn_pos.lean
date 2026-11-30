-- Prove2me | solution 1 for GlobalTheory.SepReal.IntBd.hsn_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:09:14.409152+00:00
-- url     : https://prove2.me/submissions/2aeb19da-c089-40c7-8e8a-5e725529aefd

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_0d.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientIntegralBoundsOfUnitaryLaws
import Theorems.hex_06.hex_6f.Thm_GlobalTheory_SepReal_IntBd_isUnit_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.IntBd
variable {m : ℕ} {ε : Fin m → Bool}
namespace GlobalTheory.SepReal.IntBd
theorem _root_.solution (hm : 0 < m) {x : Mat m} (hx : x ∈ UJset ε) : 0 < hsn x := by
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hne : x ≠ 0 := (isUnit_of_mem hx).ne_zero
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne (Matrix.ext h)
  have h1 : ‖x i j‖ ^ 2 ≤ ∑ b, ‖x i b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖x i b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ j)
  have h2 : ∑ b, ‖x i b‖ ^ 2 ≤ ∑ a, ∑ b, ‖x a b‖ ^ 2 :=
    Finset.single_le_sum (f := fun a => ∑ b, ‖x a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
  have h0 : 0 < ‖x i j‖ ^ 2 := pow_pos (norm_pos_iff.2 hij) 2
  unfold hsn
  exact Real.sqrt_pos.2 (by linarith)
end GlobalTheory.SepReal.IntBd
