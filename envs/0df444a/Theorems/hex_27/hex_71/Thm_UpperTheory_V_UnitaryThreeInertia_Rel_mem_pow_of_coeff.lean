-- Prove2me | Theorems.hex_27.hex_71.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_mem_pow_of_coeff
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.mem_pow_of_coeff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:29:40.492209+00:00
-- url     : https://prove2.me/theorems/27713648-5dbe-4e12-b62c-109161082484
-- title:
--   Rel: mem pow of coeff
-- statement:
--   The Rel construction uses the mem pow of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L45-L66

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_57.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_RelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Rel

theorem UpperTheory.V.UnitaryThreeInertia.Rel.mem_pow_of_coeff {O σ : Type} [CommRing O] [Fintype σ] (a : Ideal O) (M : Ideal (MvPowerSeries σ O))
    (hC : ∀ c ∈ a, C c ∈ M) (hX : ∀ i, X i ∈ M) :
    ∀ (N : ℕ) (f : MvPowerSeries σ O), (∀ n, coeff n f ∈ a ^ (N - Finsupp.degree n)) → f ∈ M ^ N := by sorry
