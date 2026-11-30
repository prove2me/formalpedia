-- Prove2me | Theorems.hex_28.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_app
-- name    : GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:19:45.351942+00:00
-- url     : https://prove2.me/theorems/28472153-d2f4-4554-8257-e940b991c602
-- title:
--   Chart Fin: sec Val app
-- statement:
--   The Chart Fin construction uses the sec Val app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L117-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatingModelChartCompat.lean#L117-L122

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']

theorem GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_app {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {f : X' ⟶ X}
    {i : Ω →+* Ω'} (hd : Dominates ξ' ξ f i) (U : X.Opens) (h : genPt ξ ∈ U) (h' : genPt ξ' ∈ f ⁻¹ᵁ U)
    (s : Γ(X, U)) : secVal ξ' (f ⁻¹ᵁ U) h' (f.app U s) = i (secVal ξ U h s) := by sorry
