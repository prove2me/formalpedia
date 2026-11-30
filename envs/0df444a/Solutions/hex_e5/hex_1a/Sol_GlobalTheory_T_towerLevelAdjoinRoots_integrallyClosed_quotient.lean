-- Prove2me | solution 1 for GlobalTheory.T.towerLevelAdjoinRoots_integrallyClosed_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:20:55.700492+00:00
-- url     : https://prove2.me/submissions/430cffcd-c7b4-4bd9-a274-d919495bc773

import Mathlib
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotient
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_36.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerLevelAdjoinRootsIntegrallyClosedQuotientStatement
import Theorems.hex_44.hex_14.Thm_GlobalTheory_K5_LevClosed_lev_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (m : ℕ), 1 ≤ m → ∀ a ∈ Lev T m, ∀ b ∈ Lev T m, b ≠ 0 →
  IsInt p (a / b) → a / b ∈ Lev T m := by
  first | exact @GlobalTheory.K5.LevClosed.lev_closed | exact GlobalTheory.K5.LevClosed.lev_closed | (intros; apply GlobalTheory.K5.LevClosed.lev_closed <;> assumption)
end _root_.GlobalTheory.T
