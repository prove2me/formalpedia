-- Prove2me | solution 1 for GlobalTheory.T.principalSeriesType_data_depend_only_on_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:03.01705+00:00
-- url     : https://prove2.me/submissions/9fbb4ca4-b2d9-4c47-bdee-55f6d55ad7db

import Mathlib
import Definitions.hex_38.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeDataDependOnlyOnUnits
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeDataDependOnlyOnUnitsStatement
import Theorems.hex_e9.hex_1f.Thm_GlobalTheory_PsType_agree_main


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ ω : Fin n → kˣ →* ℂˣ), Agree ψ ω → grp ψ = grp ω ∧ theta ψ = theta ω ∧ (Ordered ψ → Ordered ω) ∧ ∀ r, Cut ψ r → Cut ω r := by
  first | exact @GlobalTheory.PsType.agree_main | exact GlobalTheory.PsType.agree_main | (intros; apply GlobalTheory.PsType.agree_main <;> assumption)
end _root_.GlobalTheory.T
