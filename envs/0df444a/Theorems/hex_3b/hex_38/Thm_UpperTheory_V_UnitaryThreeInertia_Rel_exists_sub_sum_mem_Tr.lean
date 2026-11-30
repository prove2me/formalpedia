-- Prove2me | Theorems.hex_3b.hex_38.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_exists_sub_sum_mem_Tr
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.exists_sub_sum_mem_Tr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:32:31.107997+00:00
-- url     : https://prove2.me/theorems/3b380394-7426-4fb2-8b00-14204c1ee41f
-- title:
--   Rel: exists sub sum mem Tr
-- statement:
--   The Rel construction uses the exists sub sum mem Tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L117-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L117-L129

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

theorem UpperTheory.V.UnitaryThreeInertia.Rel.exists_sub_sum_mem_Tr {O σ : Type} [CommRing O] [Finite σ] (a : Ideal O) (N : ℕ) (wt : σ → ℤ)
    (f : MvPowerSeries σ O) : ∃ S : Finset ℤ, f - ∑ j ∈ S, wcomp O wt j f ∈ Tr σ a N := by sorry
