-- Prove2me | Theorems.hex_47.hex_cc.Thm_GlobalTheory_SubGauss_mdbar_orthProj
-- name    : GlobalTheory.SubGauss.mdbar_orthProj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:12.282665+00:00
-- url     : https://prove2.me/theorems/47cc6554-e172-543b-ac2e-2b2ddaf7fea5
-- title:
--   Sub Gauss: mdbar orth Proj
-- statement:
--   The Sub Gauss construction uses the mdbar orth Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleCurvatureFormula.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubbundleCurvatureFormula.lean#L50-L61

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_40.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleCurvatureFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.SubGauss
variable {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

theorem GlobalTheory.SubGauss.mdbar_orthProj {H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ} {z : V} (h : MContDiffAt 1 H z)
    (hh : ∀ᶠ x in 𝓝 z, (H x).IsHermitian) (hu : IsUnit (H z).det)
    (hs : IsUnit (subGram (H z)).det) (η : V) :
    mdbar (fun x => orthProj (H x)) z η = secondFormAdj H z η * quotMap m l := by sorry
