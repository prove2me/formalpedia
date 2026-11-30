-- Prove2me | solution 1 for GlobalTheory.LevDesc.isTypeLevel_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:44:37.313128+00:00
-- url     : https://prove2.me/submissions/6a0853ae-8c89-4c79-a5ea-226943db0e74

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LevelCarrying
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LevelCuspCharacters
import Definitions.hex_df.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActLevIffLevelActionOver
import Definitions.hex_d2.hex_05.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevel
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRightActFunPull
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCoprimeOfNatCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevDesc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} (Dw : Datum H) (l : Level H)
variable {Dw l}
namespace GlobalTheory.LevDesc
theorem _root_.solution {m : ℕ} (hA : l.A = 1) (hM : l.M = D.host.g 0 * D.host.g 1 * m)
    (hm : Nat.Coprime (D.host.g 0 * D.host.g 1) m) : IsTypeLevel l ∧ cofactor l = m := by
  have h : cofactor l = m := by
    rw [cofactor, hM, Nat.mul_div_cancel_left _ (Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos)]
  exact ⟨⟨hA, h ▸ hM, h ▸ hm⟩, h⟩
end GlobalTheory.LevDesc
