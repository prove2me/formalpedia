-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColumnSplitting.DomProof.summable_weighted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:19:57.111989+00:00
-- url     : https://prove2.me/submissions/9ae7c988-915c-45e7-8948-680625174dc6

import Mathlib
import Definitions.hex_eb.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SigmaFiniteParameterProductMeasure
import Definitions.hex_19.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsClopenCompactNbhdZero
import Definitions.hex_9e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainProperty
import Theorems.hex_d8.hex_fd.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_cf_nonneg
import Theorems.hex_f3.hex_d9.Thm_GlobalTheory_CompanionTheory_ColumnSplitting_DomProof_cf_le
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left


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
theorem _root_.solution {C : ℕ → ℝ} (hC : ∀ N, 0 ≤ C N) (p : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    Summable fun k => ((2 : ℝ) ^ (k + 1)) ^ p * (‖(cf C k : ℂ)‖ * a) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_two.mul_left (2 ^ p * (C (p + 1) * 2 ^ (p + 1)) * a))
  rw [Complex.norm_real, Real.norm_of_nonneg (cf_nonneg hC k)]
  have h1 := cf_le hC k (p + 1)
  have h2 : ((2 : ℝ) ^ (k + 1)) ^ p * (C (p + 1) * (2 / (2 : ℝ) ^ k) ^ (p + 1)) =
      2 ^ p * (C (p + 1) * 2 ^ (p + 1)) * (1 / 2) ^ k := by
    have h0 : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_pow, one_div, inv_pow, pow_succ (2 : ℝ) k, mul_pow, pow_succ ((2 : ℝ) ^ k) p]
    field_simp
  calc ((2 : ℝ) ^ (k + 1)) ^ p * (cf C k * a)
      ≤ ((2 : ℝ) ^ (k + 1)) ^ p * ((C (p + 1) * (2 / (2 : ℝ) ^ k) ^ (p + 1)) * a) := by gcongr
    _ = 2 ^ p * (C (p + 1) * 2 ^ (p + 1)) * a * (1 / 2) ^ k := by
        rw [← mul_assoc, h2]
        ring
end GlobalTheory.CompanionTheory.ColumnSplitting.DomProof
