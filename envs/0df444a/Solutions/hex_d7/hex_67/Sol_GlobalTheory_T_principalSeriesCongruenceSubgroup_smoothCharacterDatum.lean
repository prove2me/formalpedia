-- Prove2me | solution 1 for GlobalTheory.T.principalSeriesCongruenceSubgroup_smoothCharacterDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:06.769027+00:00
-- url     : https://prove2.me/submissions/77fbf290-b4d0-4939-bedc-91e18893ded6

import Mathlib
import Definitions.hex_4d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupSmoothCharacter
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_45.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesCongruenceSubgroupSmoothCharacterStatement
import Theorems.hex_84.hex_ee.Thm_GlobalTheory_PsType_grp_theta_datum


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), (∀ i, IsSmoothChar (ψ i)) → Ordered ψ → Datum (grp ψ) (theta ψ) ∧ IsOpen (grp ψ) := by
  first | exact @GlobalTheory.PsType.grp_theta_datum | exact GlobalTheory.PsType.grp_theta_datum | (intros; apply GlobalTheory.PsType.grp_theta_datum <;> assumption)
end _root_.GlobalTheory.T
