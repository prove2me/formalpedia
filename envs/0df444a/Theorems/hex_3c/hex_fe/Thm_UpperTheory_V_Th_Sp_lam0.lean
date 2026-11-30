-- Prove2me | Theorems.hex_3c.hex_fe.Thm_UpperTheory_V_Th_Sp_lam0
-- name    : UpperTheory.V.Th.Sp.lam0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:33.525427+00:00
-- url     : https://prove2.me/theorems/3cfe6109-5143-4277-8ee2-fd30f5c2bdaf
-- title:
--   Sp: lam0
-- statement:
--   The Sp construction uses the lam0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/Lam0.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TheoremsMuLinked/SpectralEigenvalues/Lam0.lean#L5-L7

import Mathlib
import Definitions.hex_bf.hex_eb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Lam0
import Definitions.hex_4b.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_SpectralEigenvalues_Lam0
import Theorems.hex_e8.hex_17.Thm_UpperTheory_Reformulated_B_Qf1_lam0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial

theorem UpperTheory.V.Th.Sp.lam0 :
    ∀ (O B M : Type) [CommRing O] [IsDomain O] [CommRing B] [Algebra O B] [AddCommGroup M] [Module B M] [Module.Finite B M] (x : B →ₐ[O] O), Module.annihilator B M ≤ RingHom.ker x → ∃ (lam : M →+ O) (m₀ : M), (∀ (a : B) m, lam (a • m) = x a * lam m) ∧ lam m₀ ≠ 0 := by sorry
