-- Prove2me | Theorems.hex_25.hex_ab.Thm_GlobalTheory_HSCore_Coord_AtPoints_norm_ev
-- name    : GlobalTheory.HSCore.Coord.AtPoints.norm_ev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T18:53:28.190477+00:00
-- url     : https://prove2.me/theorems/25ab9772-b0d2-5cd5-8b07-4db9c3820bef
-- title:
--   At Points: norm ev
-- statement:
--   The At Points construction uses the norm ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoordAtPoints.lean#L189-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsCoordAtPoints.lean#L189-L191

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_3b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecHeightSmulAlgebraMap
import Definitions.hex_aa.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFinrankLineBundleSectionsFiniteEtale
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoordAtPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory GlobalTheory.HSCore
variable {K : Type} [Field K] [NumberField K]
variable {G : Geo K} {s : Fin G.D → Fin G.N → K}

theorem GlobalTheory.HSCore.Coord.AtPoints.norm_ev {hs : G.IsGood s} {δ : ℕ} {Co : Coord G hs δ} {x : Fin δ ≃ RatPt G s} (h : Co.AtPoints x)
    (p : Fin δ) (τ : K →+* ℂ) (g : G.SecOn s 0) : ‖τ (Co.ev 0 g p)‖ / Co.c₂ τ p = (x p).nrm 0 τ g := by sorry
