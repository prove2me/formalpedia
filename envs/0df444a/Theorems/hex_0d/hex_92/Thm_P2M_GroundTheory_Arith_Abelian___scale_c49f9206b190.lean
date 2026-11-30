-- Prove2me | Theorems.hex_0d.hex_92.Thm_P2M_GroundTheory_Arith_Abelian___scale_c49f9206b190
-- name    : P2M_GroundTheory_Arith_Abelian___scale_c49f9206b190
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:05.27076+00:00
-- url     : https://prove2.me/theorems/0d92d39b-082c-5b81-a5ea-77559d43dc9b
-- title:
--   P2 M Ground Theory Arith Abelian   scale c49f9206b190: P2 M Ground Theory Arith Abelian   scale c49f9206b190
-- statement:
--   The P2 M Ground Theory Arith Abelian   scale c49f9206b190 construction uses the P2 M Ground Theory Arith Abelian   scale c49f9206b190 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L80-L86

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] hπ

theorem P2M_GroundTheory_Arith_Abelian___scale_c49f9206b190 (V : WeierstrassCurve 𝒪) (b₁ b₂ b₃ b₄ b₆ : 𝒪)
    (h1 : V.a₁ = π * b₁) (h2 : V.a₂ = π ^ 2 * b₂) (h3 : V.a₃ = π ^ 3 * b₃)
    (h4 : V.a₄ = π ^ 4 * b₄) (h6 : V.a₆ = π ^ 6 * b₆) :
    V.Δ = π ^ 12 * (⟨b₁, b₂, b₃, b₄, b₆⟩ : WeierstrassCurve 𝒪).Δ := by sorry

alias «GroundTheory».«Arith».«Abelian».«Δ_scale» := P2M_GroundTheory_Arith_Abelian___scale_c49f9206b190
