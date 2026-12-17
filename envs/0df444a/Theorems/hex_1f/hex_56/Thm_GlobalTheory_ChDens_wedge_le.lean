-- Prove2me | Theorems.hex_1f.hex_56.Thm_GlobalTheory_ChDens_wedge_le
-- name    : GlobalTheory.ChDens.wedge_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:41:00.490131+00:00
-- url     : https://prove2.me/theorems/1f568ff0-cdfc-59b2-8eb7-467b44637a51
-- title:
--   Ch Dens: wedge le
-- statement:
--   The Ch Dens construction uses the wedge le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityCurvatureBound.lean#L48-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityCurvatureBound.lean#L48-L98

import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_93.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBoundStatement
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityCurvatureBound
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.ChDens

theorem GlobalTheory.ChDens.wedge_le : ∀ (n : ℕ) (T : Type) [Fintype T] (μ : T → ℕ) (Hm : ∀ τ, Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ)
    (F : ∀ τ, V n → V n → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ) (G : Matrix (Fin n) (Fin n) ℂ) (C : ℝ),
    (∀ τ, (Hm τ).PosDef) → G.PosSemidef → 0 ≤ C →
    (∀ τ ξ η, opNorm (Hm τ) (Hm τ) (F τ ξ η) ≤ C * gnorm G ξ.ofLp * gnorm G η.ofLp) → ∀ ξ₁ η₁ ξ₂ η₂ : V n,
    ‖∑ τ, kappa ^ 2 / 2 * ∑ a, ∑ b, HermFrame.wedge (fun ξ η => F τ ξ η a b) (fun ξ η => F τ ξ η b a) ξ₁ η₁ ξ₂ η₂‖ ≤
      (∑ τ, 2 * ‖kappa‖ ^ 2 * (μ τ : ℝ) * C ^ 2) *
        (gnorm G ξ₁.ofLp * gnorm G η₁.ofLp * (gnorm G ξ₂.ofLp * gnorm G η₂.ofLp)) := by sorry
