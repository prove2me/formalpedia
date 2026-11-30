-- Prove2me | Theorems.hex_13.hex_ae.Thm_GlobalTheory_AbelianLetters_fderiv_eq_zero_of_smul
-- name    : GlobalTheory.AbelianLetters.fderiv_eq_zero_of_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:09:32.201494+00:00
-- url     : https://prove2.me/theorems/13aeae9c-f115-51d1-842d-8a6a70577a16
-- title:
--   Abelian Letters: fderiv eq zero of smul
-- statement:
--   The Abelian Letters construction uses the fderiv eq zero of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FderivTorusCoordinateRatioEqZeroOfTangent.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FderivTorusCoordinateRatioEqZeroOfTangent.lean#L12-L20

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.AbelianLetters

theorem GlobalTheory.AbelianLetters.fderiv_eq_zero_of_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {F u G : V → ℂ} {c : ℂ} {z : V}
    (hc : c ≠ 0) (hu : DifferentiableAt ℂ u 0) (hu0 : u 0 = 1) (hG : DifferentiableAt ℂ G 0) (hG0 : G 0 ≠ 0)
    (h : (fun t => F (c • t)) =ᶠ[nhds 0] fun t => u t * G t) (e : fderiv ℂ F 0 z = c⁻¹ * fderiv ℂ G 0 z) :
    fderiv ℂ u 0 z = 0 := by sorry
