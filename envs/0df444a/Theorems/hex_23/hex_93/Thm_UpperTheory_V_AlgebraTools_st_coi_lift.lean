-- Prove2me | Theorems.hex_23.hex_93.Thm_UpperTheory_V_AlgebraTools_st_coi_lift
-- name    : UpperTheory.V.AlgebraTools.st_coi_lift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:54:52.693543+00:00
-- url     : https://prove2.me/theorems/23934ffd-ffac-5f03-afe1-99b107c8cb99
-- title:
--   Algebra Tools: st coi lift
-- statement:
--   The Algebra Tools construction uses the st coi lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/StCoiLift.lean#L140-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/StCoiLift.lean#L140-L258

import Definitions.hex_8f.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InvAlg
import Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
import Definitions.hex_fe.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IdemLiftComplete
import Definitions.hex_f6.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_StCoiLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix IsLocalRing TensorProduct UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.st_coi_lift :
    ∀ {B E : Type} [CommRing B] [Ring E] [Algebra B E] (T : TrInv B E) (I : Ideal B) [IsAdicComplete I E] {F : Type} [CommRing F] [Algebra B F] {ι : Type} [Fintype ι] [DecidableEq ι] (r : E →ₐ[B] Matrix ι ι F), IsUnit (2 : B) → I ≤ RingHom.ker (algebraMap B F) → (∀ x, r x = 0 → ∃ M : ℕ, x ^ M ∈ I • (⊤ : Submodule B E)) → (∀ x, r (T.st x) = (r x)ᵀ) → (∀ i, ∃ y, r y = single i i 1) → ∃ ep : ι → E, CompleteOrthogonalIdempotents ep ∧ (∀ i, T.st (ep i) = ep i) ∧ ∀ i, r (ep i) = single i i 1 := by sorry
