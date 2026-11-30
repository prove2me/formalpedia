-- Prove2me | Theorems.hex_20.hex_14.Thm_GlobalTheory_SNCComp_CompAtlas_analyticAt_trans
-- name    : GlobalTheory.SNCComp.CompAtlas.analyticAt_trans
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:02:14.23659+00:00
-- url     : https://prove2.me/theorems/20142436-f425-5635-85cf-656eafbda8d2
-- title:
--   Comp Atlas: analytic At trans
-- statement:
--   The Comp Atlas construction uses the analytic At trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean#L126-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SncComponentHolomorphicAtlas.lean#L126-L140

import Mathlib
import Definitions.hex_1a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSNCAtlasOfIsEmpty
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_97.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentHolomorphicAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt GlobalTheory.SNCComp
open scoped ENNReal
open GlobalTheory GlobalTheory.SNCComp GlobalTheory.SNCComp.CompAtlas
open Set Topology Filter
noncomputable section
open scoped Classical

theorem GlobalTheory.SNCComp.CompAtlas.analyticAt_trans {m : ℕ} {Y : Type} [TopologicalSpace Y] (B : FinHolAtlas m Y)
    {χ χ' : OpenPartialHomeomorph Y (Fin m → ℂ)} (h : IsCompatChart B χ) (h' : IsCompatChart B χ')
    {p : Fin m → ℂ} (hp : p ∈ χ.target) (hp' : χ.symm p ∈ χ'.source) :
    AnalyticAt ℂ (χ' ∘ χ.symm) p := by sorry
