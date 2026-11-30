-- Prove2me | Theorems.hex_18.hex_cd.Thm_GroundTheory_Arith_Abelian_knBound_of_rel
-- name    : GroundTheory.Arith.Abelian.knBound_of_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:32:19.984172+00:00
-- url     : https://prove2.me/theorems/18cdac8c-6819-5ee2-83ad-5a47f08742f3
-- title:
--   Abelian: kn Bound of rel
-- statement:
--   The Abelian construction uses the kn Bound of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronBound.lean#L117-L121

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

theorem GroundTheory.Arith.Abelian.knBound_of_rel {T : Type*} (s : Finset T) (R : (curveK K W).Point → T → Prop)
    (hex : ∀ P, P ∉ E0Set K W → ∃ t ∈ s, R P t)
    (hinj : ∀ P Q t, P ∉ E0Set K W → Q ∉ E0Set K W → R P t → R Q t → P - Q ∈ E0Set K W) :
    KNBound K W (s.card + 1) := by sorry
