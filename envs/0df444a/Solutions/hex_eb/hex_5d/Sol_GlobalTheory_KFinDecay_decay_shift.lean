-- Prove2me | solution 1 for GlobalTheory.KFinDecay.decay_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:32:22.629609+00:00
-- url     : https://prove2.me/submissions/204d30a9-6725-45e4-9d13-c665ede2afa3

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_e2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IrreducibleKStableFiniteSubspace
import Definitions.hex_c3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompactUnitaryFiniteInvariantSubspace
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_07.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientDecayKFiniteSecondVector
import Theorems.hex_bb.hex_a8.Thm_GlobalTheory_KFinDecay_hsn_mul_le
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
open GlobalTheory GlobalTheory.KFinDecay
variable {n : ℕ}
namespace GlobalTheory.KFinDecay
theorem _root_.solution {N : ℕ} {C B : ℝ} {f : Matrix (Fin n) (Fin n) ℂ → ℂ} {g h h' : Matrix (Fin n) (Fin n) ℂ}
    (hC : ‖f (g * h)‖ * (1 + hsn (g * h)) ^ N ≤ C) (hh : h * h' = 1) (hB : hsn h' ≤ B) :
    ‖f (g * h)‖ * (1 + hsn g) ^ N ≤ C * (1 + B) ^ N := by
  have e : g = g * h * h' := by rw [Matrix.mul_assoc, hh, Matrix.mul_one]
  have hB0 : 0 ≤ B := (hsn_nonneg _).trans hB
  have h1 : hsn g ≤ hsn (g * h) * B := by
    calc hsn g = hsn (g * h * h') := by rw [← e]
      _ ≤ hsn (g * h) * hsn h' := hsn_mul_le _ _
      _ ≤ hsn (g * h) * B := mul_le_mul_of_nonneg_left hB (hsn_nonneg _)
  have h2 : 1 + hsn g ≤ (1 + hsn (g * h)) * (1 + B) := by
    nlinarith [hsn_nonneg (g * h), hsn_nonneg g]
  calc ‖f (g * h)‖ * (1 + hsn g) ^ N ≤ ‖f (g * h)‖ * ((1 + hsn (g * h)) ^ N * (1 + B) ^ N) := by
        rw [← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hsn_nonneg g]) h2 N) (norm_nonneg _)
    _ = (‖f (g * h)‖ * (1 + hsn (g * h)) ^ N) * (1 + B) ^ N := by ring
    _ ≤ C * (1 + B) ^ N := mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) _)
end GlobalTheory.KFinDecay
