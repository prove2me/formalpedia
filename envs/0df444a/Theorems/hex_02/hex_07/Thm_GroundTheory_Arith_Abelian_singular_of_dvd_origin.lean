-- Prove2me | Theorems.hex_02.hex_07.Thm_GroundTheory_Arith_Abelian_singular_of_dvd_origin
-- name    : GroundTheory.Arith.Abelian.singular_of_dvd_origin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:48.589626+00:00
-- url     : https://prove2.me/theorems/02072f15-7f70-5e83-a9b8-7e6301b47d7d
-- title:
--   Abelian: singular of dvd origin
-- statement:
--   The Abelian construction uses the singular of dvd origin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L204-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L204-L211

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
omit [IsFractionRing 𝒪 K]

theorem GroundTheory.Arith.Abelian.singular_of_dvd_origin (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) {x y : 𝒪} (hx : π ∣ x)
    (hy : π ∣ y) : ¬(curveRed W).Nonsingular (residue 𝒪 x) (residue 𝒪 y) := by sorry
