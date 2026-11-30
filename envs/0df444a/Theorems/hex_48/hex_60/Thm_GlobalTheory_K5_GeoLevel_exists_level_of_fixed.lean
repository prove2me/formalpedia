-- Prove2me | Theorems.hex_48.hex_60.Thm_GlobalTheory_K5_GeoLevel_exists_level_of_fixed
-- name    : GlobalTheory.K5.GeoLevel.exists_level_of_fixed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:17.027496+00:00
-- url     : https://prove2.me/theorems/4860703d-7647-5f42-bbde-90eb6f49d4ca
-- title:
--   Geo Level: exists level of fixed
-- statement:
--   The Geo Level construction uses the exists level of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteLevelApproxOfGeometricInvariantModPo.lean#L35-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFiniteLevelApproxOfGeometricInvariantModPo.lean#L35-L88

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_17.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmallTracesSubgroupGaloisTowerTopStatement
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantsFromFiniteLevel
import Definitions.hex_8c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteLevelApproxOfGeometricInvariantModPo
import Theorems.hex_5a.hex_78.Thm_GlobalTheory_K5_FinLevel_exists_level_of_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.GeoLevel
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]

theorem GlobalTheory.K5.GeoLevel.exists_level_of_fixed (hClo : IsClo p Ω) (T : Tower p Ω) (y : Ω)
    (hy : ∀ h ∈ Ggeo p Ω ⊓ ⨅ n, Gn T n, h y = y) :
    ∃ N, ∀ g ∈ Ggeo p Ω ⊓ MulAction.stabilizer (Gal p Ω) (T.qq N), g y = y := by sorry
