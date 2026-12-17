-- Prove2me | Theorems.hex_2d.hex_8a.Thm_GlobalTheory_ToroidalCompactificationData_exists_isBdOf
-- name    : GlobalTheory.ToroidalCompactificationData.exists_isBdOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:51:09.862486+00:00
-- url     : https://prove2.me/theorems/2d8a979f-8b4e-5e43-a26a-520780d9b70f
-- title:
--   Toroidal Compactification Data: exists is Bd Of
-- statement:
--   The Toroidal Compactification Data construction uses the exists is Bd Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundaryOfTorusData.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBoundaryOfTorusData.lean#L13-L25

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPositiveHermitianFormDomainStatement
import Definitions.hex_0d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KaehlerPotentialComparisonDomainStatement
import Definitions.hex_ee.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvarianceStatement
import Definitions.hex_1f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricsSmoothStatement
import Definitions.hex_9e.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeNormSmoothStatement
import Definitions.hex_dc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff

theorem GlobalTheory.ToroidalCompactificationData.exists_isBdOf : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (x : ToroidalCompactificationData s), ∃ B, IsBdOf x L B := by sorry
