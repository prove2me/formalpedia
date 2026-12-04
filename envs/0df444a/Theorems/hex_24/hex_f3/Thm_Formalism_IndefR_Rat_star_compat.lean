-- Prove2me | Theorems.hex_24.hex_f3.Thm_Formalism_IndefR_Rat_star_compat
-- name    : Formalism.IndefR.Rat.star_compat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:42:44.495176+00:00
-- url     : https://prove2.me/theorems/24f30c63-0381-5e5a-b4cb-e09fdece370f
-- title:
--   Rat: star compat
-- statement:
--   The Rat construction uses the star compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RangeAdjointRat.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RationalAdjoints/RangeAdjointRat.lean#L14-L25

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData

theorem Formalism.IndefR.Rat.star_compat {K : Type} [Field K] [StarRing K] (σ : K →+* ℂ) {F : Type} [AddCommGroup F] [Module K F]
    {FC : Type} [NormedAddCommGroup FC] [InnerProductSpace ℂ FC] (jR : F →ₛₗ[σ] FC) (h : F →ₗ⋆[K] F →ₗ[K] K)
    (hiso : ∀ x y, ⟪jR x, jR y⟫_ℂ = σ (h x y)) (x : F) (hx : jR x ≠ 0) (a : K) :
    σ (star a) = starRingEnd ℂ (σ a) := by sorry
