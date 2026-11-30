-- Prove2me | solution 1 for GlobalTheory.dualForm_inv_mem_subfield
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:56:47.31281+00:00
-- url     : https://prove2.me/submissions/3e5a39a0-fa09-487b-a7a9-3fc16fedf04f

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DualFormInvMemSubfield
import Theorems.hex_84.hex_35.Thm_GlobalTheory_dualForm_ringHom_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {K : Type} [Field K] (K0 : Subfield K) {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (hH : ∀ i j, H i j ∈ K0) (i j : Fin n) : H⁻¹ i j ∈ K0 := by
  set H0 : Matrix (Fin n) (Fin n) K0 := Matrix.of fun a b => ⟨H a b, hH a b⟩
  have hmap : H0.map K0.subtype = H := by ext a b; rfl
  rw [← hmap, ← dualForm_ringHom_inv]
  exact (H0⁻¹ i j).2
end GlobalTheory
