-- Prove2me | Theorems.hex_1a.hex_62.Thm_GlobalTheory_IntegralAtBothPrimes_den_coprime_of_norm_le_one
-- name    : GlobalTheory.IntegralAtBothPrimes.den_coprime_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:11.641775+00:00
-- url     : https://prove2.me/theorems/1a62bd52-3065-5109-b20c-bd739cd8f202
-- title:
--   Integral At Both Primes: den coprime of norm le one
-- statement:
--   The Integral At Both Primes construction uses the den coprime of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCoprimeMulIntegral.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsCoprimeMulIntegral.lean#L11-L27

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield GlobalTheory.PlaceComponents
open GlobalTheory GlobalTheory.IntegralAtBothPrimes

theorem GlobalTheory.IntegralAtBothPrimes.den_coprime_of_norm_le_one {p : ℕ} [hp : Fact p.Prime] (q : ℚ) (h : ‖(q : ℂ_[p])‖ ≤ 1) :
    Nat.Coprime q.den p := by sorry
