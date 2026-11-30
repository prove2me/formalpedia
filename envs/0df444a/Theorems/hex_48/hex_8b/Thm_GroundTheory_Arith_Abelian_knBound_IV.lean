-- Prove2me | Theorems.hex_48.hex_8b.Thm_GroundTheory_Arith_Abelian_knBound_IV
-- name    : GroundTheory.Arith.Abelian.knBound_IV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:32:33.242204+00:00
-- url     : https://prove2.me/theorems/488b510d-6e6c-549d-ab18-335dda54a6d5
-- title:
--   Abelian: kn Bound IV
-- statement:
--   The Abelian construction uses the kn Bound IV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L180-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L180-L221

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.knBound_IV (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π * A₃)
    (h4 : π ^ 2 ∣ W.a₄) (h6 : W.a₆ = π ^ 2 * A₆)
    (hD : ∀ x y Y : 𝒪, W.toAffine.Equation x y → π ∣ x → y = π * Y → ¬π ∣ 2 * Y + A₃) :
    KNBound K W 3 := by sorry
