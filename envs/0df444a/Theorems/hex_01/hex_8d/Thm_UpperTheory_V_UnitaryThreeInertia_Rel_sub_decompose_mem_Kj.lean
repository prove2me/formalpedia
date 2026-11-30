-- Prove2me | Theorems.hex_01.hex_8d.Thm_UpperTheory_V_UnitaryThreeInertia_Rel_sub_decompose_mem_Kj
-- name    : UpperTheory.V.UnitaryThreeInertia.Rel.sub_decompose_mem_Kj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:26:00.956911+00:00
-- url     : https://prove2.me/theorems/018d18c2-b26f-4f9c-a71f-c4193354249b
-- title:
--   Rel: sub decompose mem Kj
-- statement:
--   The Rel construction uses the sub decompose mem Kj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L253-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/RelAlg.lean#L253-L264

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
variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [Algebra O A] [IsCO O A]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜]

theorem UpperTheory.V.UnitaryThreeInertia.Rel.sub_decompose_mem_Kj {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (j : ℤ) {x : A} (hx : x ∈ J) :
    x - (DirectSum.decompose 𝒜 x j : A) ∈ Kj 𝒜 J j := by sorry
