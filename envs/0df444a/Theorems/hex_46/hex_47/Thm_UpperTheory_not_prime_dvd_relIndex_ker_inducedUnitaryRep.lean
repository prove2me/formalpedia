-- Prove2me | Theorems.hex_46.hex_47.Thm_UpperTheory_not_prime_dvd_relIndex_ker_inducedUnitaryRep
-- name    : UpperTheory.not_prime_dvd_relIndex_ker_inducedUnitaryRep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:47:02.571431+00:00
-- url     : https://prove2.me/theorems/4647cc47-9263-56e1-b83f-e5a77ba8805b
-- title:
--   Upper Theory: not prime dvd rel Index ker induced Unitary Rep
-- statement:
--   The Upper Theory construction uses the not prime dvd rel Index ker induced Unitary Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/NotPrimeDvdRelIndexKerInducedUnitaryRep.lean#L5-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/NotPrimeDvdRelIndexKerInducedUnitaryRep.lean#L5-L39

import Definitions.hex_79.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BoxDefs
import Definitions.hex_cb.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NotPrimeDvdRelIndexKerInducedUnitaryRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.U3 UpperTheory.V.Alg

theorem UpperTheory.not_prime_dvd_relIndex_ker_inducedUnitaryRep :
    ∀ (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [Finite k] [CharP k l], l ≠ 2 → ∀ {Γ : Type} [Group Γ] (η : Γ →* ℤˣ) (Ψ : Γ →* kˣ) (I : Subgroup Γ),
          ¬ l ∣ (I ⊓ (r0 η Ψ).ker).relIndex I := by sorry
