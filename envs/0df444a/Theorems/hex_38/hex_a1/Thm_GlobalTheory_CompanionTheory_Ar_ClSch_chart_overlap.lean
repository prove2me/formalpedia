-- Prove2me | Theorems.hex_38.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_chart_overlap
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.chart_overlap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:32:42.958792+00:00
-- url     : https://prove2.me/theorems/38a1d39c-feb9-4ba5-99ac-c30d9bfc06c5
-- title:
--   Cl Sch: chart overlap
-- statement:
--   The Cl Sch construction uses the chart overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L691-L716
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L691-L716

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.chart_overlap {c d : κ} (hc : x c ≠ 0) (hd : x d ≠ 0)
    (p : Spec (.of (Away (grading o x) (coord (o := o) (x := x) d))))
    (s : Away (grading o x) (coord (o := o) (x := x) d))
    (hs : chartVal (coord d) (unit_coord hd) s = x c / x d) (hp : s ∉ p.asIdeal) :
    ∃ p', Proj.awayι (grading o x) (coord c) (coord_mem c) one_pos p' =
      Proj.awayι (grading o x) (coord d) (coord_mem d) one_pos p := by sorry
