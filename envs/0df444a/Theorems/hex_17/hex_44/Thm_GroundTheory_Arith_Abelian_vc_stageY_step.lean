-- Prove2me | Theorems.hex_17.hex_44.Thm_GroundTheory_Arith_Abelian_vc_stageY_step
-- name    : GroundTheory.Arith.Abelian.vc_stageY_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:59.175012+00:00
-- url     : https://prove2.me/theorems/174492b1-ad06-57ae-8f20-1b507f88b763
-- title:
--   Abelian: vc stage Y step
-- statement:
--   The Abelian construction uses the vc stage Y step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L108-L119

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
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
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.vc_stageY_step {j : ℕ} (hS : StageY π j W) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ j * A₃)
    (h6 : W.a₆ = π ^ (2 * j) * A₆) {Y₁ : 𝒪} (hQ : π ∣ Y₁ ^ 2 + A₃ * Y₁ - A₆)
    (hD : π ∣ 2 * Y₁ + A₃) : StageX π j ((⟨1, 0, 0, π ^ j * Y₁⟩ : VariableChange 𝒪) • W) := by sorry
