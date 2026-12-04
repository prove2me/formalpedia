-- Prove2me | Theorems.hex_1d.hex_e2.Thm_UpperTheory_V_Z_J_archUp
-- name    : UpperTheory.V.Z.J.archUp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:04:25.727883+00:00
-- url     : https://prove2.me/theorems/1de25433-878e-53f5-bb75-bd18c7c02a4b
-- title:
--   J: arch Up
-- statement:
--   The J construction uses the arch Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/ArchUp.lean#L61-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LinkedUnramifiedChains/CrystallineCardinalities/ArchUp.lean#L61-L81

import Definitions.hex_83.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_UnitStep
import Definitions.hex_2e.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_CrystallineCardinalities_ArchUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr UpperTheory.V.Z.J

theorem UpperTheory.V.Z.J.archUp :
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O], (l : O) ≠ 0 → l ≠ 2 → ∀ (x : GG 3 O), x * x = 1 → x.right = -1 → ∀ k, 0 < k → {X : Matrix (Fin 3) (Fin 3) (Ok l O k) | GG.ad 3 (Ok l O k) (GG.map (Ideal.Quotient.mk _) x) X = X}.ncard ≤ Nat.card (Ok l O k) ^ 3 := by sorry
