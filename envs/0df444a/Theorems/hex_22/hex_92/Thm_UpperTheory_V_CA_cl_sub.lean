-- Prove2me | Theorems.hex_22.hex_92.Thm_UpperTheory_V_CA_cl_sub
-- name    : UpperTheory.V.CA.cl_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:13.499142+00:00
-- url     : https://prove2.me/theorems/2292b97f-a0a7-5e6e-b9e4-7c69014ac251
-- title:
--   CA: cl sub
-- statement:
--   The CA construction uses the cl sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/ClSub.lean#L315-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/ClSub.lean#L315-L339

import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_a0.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsNoetherianRingOfIsAdicComplete
import Definitions.hex_74.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_ClSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.CA ReciprocityTheory.CA

theorem UpperTheory.V.CA.cl_sub :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (R : Type) [CommRing R] [Algebra O R] [IsLocalRing R], IsCL O R → ∃ S : Subalgebra O R, (∀ c, c ∈ S ↔ ∃ a : O, c - algebraMap O R a ∈ maximalIdeal R) ∧ Module.Finite S R ∧ ∃ _ : IsCO O S, ∀ (N : ℕ) (c : S), c ∈ maximalIdeal S ^ N ↔ (c : R) ∈ maximalIdeal R ^ N := by sorry
