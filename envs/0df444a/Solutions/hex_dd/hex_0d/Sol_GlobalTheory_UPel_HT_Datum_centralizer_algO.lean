-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.centralizer_algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:04:36.571266+00:00
-- url     : https://prove2.me/submissions/1284a54e-26e6-47d5-8e70-9fd24726a401

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution : Subalgebra.centralizer ℚ (D.algO : Set (Module.End ℚ D.VQ)) = D.endO := by
  apply le_antisymm
  · exact Subalgebra.centralizer_le ℚ _ _ (Algebra.subset_adjoin)
  · intro g hg
    rw [Subalgebra.mem_centralizer_iff]
    intro h hh
    have hle : D.algO ≤ Subalgebra.centralizer ℚ ({g} : Set (Module.End ℚ D.VQ)) := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨b, rfl⟩
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      rintro _ rfl
      exact (D.mem_endO.1 hg b).symm
    exact ((Subalgebra.mem_centralizer_iff ℚ).1 (hle hh) g rfl).symm
end Datum
end GlobalTheory.UPel.HT
