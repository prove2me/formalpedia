-- Prove2me | Theorems.hex_22.hex_87.Thm_GroundTheory_Arith_Abelian_coeff_single_subst_pair
-- name    : GroundTheory.Arith.Abelian.coeff_single_subst_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:42.143664+00:00
-- url     : https://prove2.me/theorems/2287b22a-0ada-5887-b059-abb96809a8bc
-- title:
--   Abelian: coeff single subst pair
-- statement:
--   The Abelian construction uses the coeff single subst pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L373-L394
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L373-L394

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}

theorem GroundTheory.Arith.Abelian.coeff_single_subst_pair [DecidableEq τ] {G : MvPowerSeries (Fin 2) R} {c₀ c₁ : R}
    (hG : (2 : ℕ∞) ≤ MvPowerSeries.order (G - (MvPowerSeries.C c₀ * MvPowerSeries.X 0 +
      MvPowerSeries.C c₁ * MvPowerSeries.X 1)))
    {a b : MvPowerSeries τ R} (ha : MvPowerSeries.constantCoeff a = 0)
    (hb : MvPowerSeries.constantCoeff b = 0) (i : τ) :
    MvPowerSeries.coeff (Finsupp.single i 1) (MvPowerSeries.subst ![a, b] G) =
      c₀ * MvPowerSeries.coeff (Finsupp.single i 1) a +
        c₁ * MvPowerSeries.coeff (Finsupp.single i 1) b := by sorry
