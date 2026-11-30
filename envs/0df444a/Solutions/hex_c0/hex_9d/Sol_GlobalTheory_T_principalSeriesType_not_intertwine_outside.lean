-- Prove2me | solution 1 for GlobalTheory.T.principalSeriesType_not_intertwine_outside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:47.107755+00:00
-- url     : https://prove2.me/submissions/ccd03fd2-fc33-497d-922f-212216761754

import Mathlib
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutside
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeNotIntertwineOutsideStatement
import Theorems.hex_7f.hex_85.Thm_GlobalTheory_PsType_not_intertwine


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ y ∈ KO k (Fin n), y ∉ grp ψ → ∃ j ∈ grp ψ, y * j * y⁻¹ ∈ grp ψ ∧ theta ψ j ≠ theta ψ (y * j * y⁻¹) := by
  first | exact @GlobalTheory.PsType.not_intertwine | exact GlobalTheory.PsType.not_intertwine | (intros; apply GlobalTheory.PsType.not_intertwine <;> assumption)
end _root_.GlobalTheory.T
