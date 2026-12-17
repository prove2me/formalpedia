-- Prove2me | Theorems.hex_19.hex_e3.Thm_GlobalTheory_ArchLim_ChTwoDens_alt_sum_two
-- name    : GlobalTheory.ArchLim.ChTwoDens.alt_sum_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:34:00.760742+00:00
-- url     : https://prove2.me/theorems/19e36d54-6ad0-5aea-a498-9e55453e866e
-- title:
--   Ch Two Dens: alt sum two
-- statement:
--   The Ch Two Dens construction uses the alt sum two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityChartFormula.lean#L41-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernDensityChartFormula.lean#L41-L56

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_5e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityChartFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.ChTwoDens

theorem GlobalTheory.ArchLim.ChTwoDens.alt_sum_two {e : ℕ} (J B : Matrix (Fin (e + 2)) (Fin (e + 2)) ℂ) (C : Fin e → Fin (e + 2) → ℂ) :
    ∑ s : Equiv.Perm (Fin (e + 2)), ((Equiv.Perm.sign s : ℤ) : ℂ) *
        ((∑ a, ∑ c, J a (s 0) * J c (s 1) * B a c) * ∏ i : Fin e, ∑ a, J a (s i.succ.succ) * C i a) =
      J.det * ∑ s : Equiv.Perm (Fin (e + 2)), ((Equiv.Perm.sign s : ℤ) : ℂ) *
        (B (s 0) (s 1) * ∏ i : Fin e, C i (s i.succ.succ)) := by sorry
