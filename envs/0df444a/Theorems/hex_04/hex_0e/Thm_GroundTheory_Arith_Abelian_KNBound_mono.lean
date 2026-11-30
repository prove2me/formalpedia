-- Prove2me | Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
-- name    : GroundTheory.Arith.Abelian.KNBound.mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:32:18.917658+00:00
-- url     : https://prove2.me/theorems/040e0886-5842-5a8d-97c7-7d0db4a4922d
-- title:
--   KNBound: mono
-- statement:
--   The KNBound construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L107-L109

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

theorem GroundTheory.Arith.Abelian.KNBound.mono {W : WeierstrassCurve 𝒪} [(W.map (algebraMap 𝒪 K)).IsElliptic] {n m : ℕ}
    (h : KNBound K W n) (hnm : n ≤ m) : KNBound K W m := by sorry
