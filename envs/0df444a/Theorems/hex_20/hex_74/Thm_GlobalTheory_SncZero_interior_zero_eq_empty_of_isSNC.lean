-- Prove2me | Theorems.hex_20.hex_74.Thm_GlobalTheory_SncZero_interior_zero_eq_empty_of_isSNC
-- name    : GlobalTheory.SncZero.interior_zero_eq_empty_of_isSNC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:21:10.266483+00:00
-- url     : https://prove2.me/theorems/2074c50a-1f97-54b8-88cb-ff1b37cdaf5c
-- title:
--   Snc Zero: interior zero eq empty of is SNC
-- statement:
--   The Snc Zero construction uses the interior zero eq empty of is SNC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionDiagonalInteriorEmpty.lean#L18-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionDiagonalInteriorEmpty.lean#L18-L46

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_c6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionDiagonalInteriorEmpty
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
open GlobalTheory GlobalTheory.SncZero

theorem GlobalTheory.SncZero.interior_zero_eq_empty_of_isSNC {e : ℕ} {X : Type} [TopologicalSpace X]
    (At : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) {r : ℕ} (mu : Fin r → ℕ)
    (D : Fin r → Set X) (hs : IsSection At L s)
    (hn : ReciprocityTheory.AnForm.M.IsSNC At L s mu D) : interior {y | s y y = 0} = ∅ := by sorry
