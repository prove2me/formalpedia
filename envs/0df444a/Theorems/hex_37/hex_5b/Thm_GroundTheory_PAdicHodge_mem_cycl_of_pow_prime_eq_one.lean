-- Prove2me | Theorems.hex_37.hex_5b.Thm_GroundTheory_PAdicHodge_mem_cycl_of_pow_prime_eq_one
-- name    : GroundTheory.PAdicHodge.mem_cycl_of_pow_prime_eq_one
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:41:59.61154+00:00
-- url     : https://prove2.me/theorems/375bff90-e865-4257-a312-ce5965f8b9ab
-- title:
--   PAdic Hodge: mem cycl of pow prime eq one
-- statement:
--   The PAdic Hodge construction uses the mem cycl of pow prime eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CyclotomicTower.lean#L434-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/CyclotomicTower.lean#L434-L438

import Mathlib
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_a3.hex_c5.Def_GroundTheory_PAdicHodge_CyclotomicField
import Definitions.hex_de.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormNatCastPrime
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open IntermediateField Polynomial Module
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem GroundTheory.PAdicHodge.mem_cycl_of_pow_prime_eq_one {k : ℕ} (hk : 1 ≤ k) {ε : PadicAlgCl p} (hε : ε ^ p = 1) :
    ε ∈ cycl p k := by sorry
