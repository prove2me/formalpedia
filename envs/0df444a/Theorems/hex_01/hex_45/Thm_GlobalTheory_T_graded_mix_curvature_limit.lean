-- Prove2me | Theorems.hex_01.hex_45.Thm_GlobalTheory_T_graded_mix_curvature_limit
-- name    : GlobalTheory.T.graded_mix_curvature_limit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:14:25.201588+00:00
-- url     : https://prove2.me/theorems/0145090e-de13-59c6-89fd-a0629d377e16
-- title:
--   T: graded mix curvature limit
-- statement:
--   The T construction uses the graded mix curvature limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMixCurvatureLimitStatement.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedMixCurvatureLimitStatement.lean#L15-L22

import Mathlib
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMixCurvatureLimit
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_e8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMixCurvatureLimitStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.graded_mix_curvature_limit : ∀ {n m : ℕ} (H₀ H : V n → Matrix (Fin m) (Fin m) ℂ) (ρ : V n → ℝ) (u : V n),
    (∀ i k, ContDiffAt ℝ 2 (fun v => H₀ v i k) u) → (∀ i k, ContDiffAt ℝ 2 (fun v => H v i k) u) →
    ContDiffAt ℝ 2 ρ u → IsUnit (H₀ u).det → IsUnit (H u).det → ∀ ξ η : V n,
    Tendsto (fun c : ℝ => curv (fun v => GlobalTheory.GradedNorm.mix (1 / (1 + c * ρ v)) (H₀ v) (H v)) u ξ η) (𝓝 0)
        (𝓝 (curv H u ξ η)) ∧
      Tendsto (fun c : ℝ => curv (fun v => GlobalTheory.HermFrame.dualGram (GlobalTheory.GradedNorm.mix (1 / (1 + c * ρ v))
        (GlobalTheory.HermFrame.dualGram (H₀ v)) (GlobalTheory.HermFrame.dualGram (H v)))) u ξ η) (𝓝 0) (𝓝 (curv H u ξ η)) := by sorry
