-- Prove2me | solution 1 for GlobalTheory.T.eq_zero_of_mem_twistedJacquetKernel_upperUnitriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:28.016838+00:00
-- url     : https://prove2.me/submissions/430afbb3-c911-4d79-befa-dac82faf810b

import Mathlib
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfMemTwistedJacquetKernelUpperUnitriangula
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_6c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfMemTwistedJacquetKernelUpperUnitriangulaStatement
import Theorems.hex_ed.hex_be.Thm_GlobalTheory_PsType_eq_zero_of_mem_twKer_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → ∀ v ∈ twKer π (unipB k (Fin n)) 1, IsEig π (grp ψ) (theta ψ) v → v = 0 := by
  first | exact @GlobalTheory.PsType.eq_zero_of_mem_twKer_unipB | exact GlobalTheory.PsType.eq_zero_of_mem_twKer_unipB | (intros; apply GlobalTheory.PsType.eq_zero_of_mem_twKer_unipB <;> assumption)
end _root_.GlobalTheory.T
