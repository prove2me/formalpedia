-- Prove2me | Theorems.hex_18.hex_ae.Thm_GlobalTheory_SchurUnitary_fderiv_frac
-- name    : GlobalTheory.SchurUnitary.fderiv_frac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:29:11.346203+00:00
-- url     : https://prove2.me/theorems/18aed303-a0dc-5bf0-9e73-52fcab9664d3
-- title:
--   Schur Unitary: fderiv frac
-- statement:
--   The Schur Unitary construction uses the fderiv frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticFixingIWithDerivative.lean#L19-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticFixingIWithDerivative.lean#L19-L43

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Definitions.hex_eb.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticFixingIWithDerivative
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchurUnitary
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.SchurUnitary.fderiv_frac {n : Type} [Fintype n] [DecidableEq n] {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →ₗ[ℂ] Matrix n n ℂ) (S : Matrix n n ℂ →ₗ[ℂ] F) (a b c d R : Matrix n n ℂ) (x : E)
    (hR : (c * T x + d) * R = 1) (v : E) :
    fderiv ℂ (fun s => S ((a * T s + b) * (c * T s + d)⁻¹)) x v =
      S (a * T v * R - (a * T x + b) * (R * (c * T v) * R)) := by sorry
