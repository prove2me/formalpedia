-- Prove2me | solution 1 for GlobalTheory.T.fixed_by_automorphisms_mem_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:42:52.768231+00:00
-- url     : https://prove2.me/submissions/ecc55118-baae-428d-a9a8-c344ae88db97

import Mathlib
import Definitions.hex_cc.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemField
import Mathlib
import Definitions.hex_fe.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemFieldStatement
import Theorems.hex_58.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_of_fixed_aut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : IntermediateField ℚ ℂ) (c : ℂ), FiniteDimensional ℚ F → (∀ g : ℂ ≃+* ℂ, (∀ a ∈ F, g a = a) → g c = c) → c ∈ F := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.mem_of_fixed_aut | exact GlobalTheory.CompanionTheory.Ar.Flat.mem_of_fixed_aut | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.mem_of_fixed_aut <;> assumption)
end _root_.GlobalTheory.T
