-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.le_cf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:38.017481+00:00
-- url     : https://prove2.me/submissions/d583d7a2-9bf4-4fca-92ab-c3dfbf17c1a7

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open GlobalTheory.RegSch (ikS projS Lvl)
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
open GlobalTheory.CompanionTheory.ColumnSplitting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColumnSplitting GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
theorem _root_.solution {C : ℕ → ℝ} (hC : ∀ N, 0 ≤ C N) {r y : ℝ} (hr : 0 ≤ r) (h : ∀ N : ℕ, (1 + r) ^ N * y ≤ C N) {k : ℕ}
    (hk : (2 : ℝ) ^ k ≤ 2 * (1 + r)) : y ≤ cf C k := by
  refine le_ciInf fun N => ?_
  have h1 : (0 : ℝ) < 1 + r := by linarith
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h3 : 1 / (1 + r) ≤ 2 / (2 : ℝ) ^ k := by
    rw [div_le_div_iff₀ h1 h2]
    linarith
  have h4 : y ≤ C N * (1 / (1 + r)) ^ N := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact h N
  exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h3 N) (hC N))
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
