-- Prove2me | Theorems.hex_0f.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_OrVert_LieCmp_span_image_span
-- name    : GlobalTheory.CompanionTheory.Ar.OrVert.LieCmp.span_image_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:16:53.239822+00:00
-- url     : https://prove2.me/theorems/0fecd668-f6b3-5e49-8462-5ebf1fa2a3ec
-- title:
--   Lie Cmp: span image span
-- statement:
--   The Lie Cmp construction uses the span image span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompCompareFlag.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompCompareFlag.lean#L47-L50

import Mathlib
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_bf.hex_4c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTail
import Definitions.hex_a7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert GlobalTheory.CompanionTheory.Ar.OrVert.LieCmp
variable {Ω Ω₀ F F₀ : Type} [Field Ω] [Field Ω₀] [AddCommGroup F] [Module Ω F] [AddCommGroup F₀] [Module Ω₀ F₀]

theorem GlobalTheory.CompanionTheory.Ar.OrVert.LieCmp.span_image_span (i : Ω₀ →+* Ω) (ι : F₀ →+ F) (hι : ∀ (a : Ω₀) (e : F₀), ι (a • e) = i a • ι e)
    (W : Subring Ω) (A : Subring Ω₀) (h : ∀ a ∈ A, i a ∈ W) (T : Set F₀) :
    Submodule.span W (ι '' ((Submodule.span A T : Submodule A F₀) : Set F₀)) = Submodule.span W (ι '' T) := by sorry
