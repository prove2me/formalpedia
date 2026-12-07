-- Prove2me | solution 1 for UpperTheory.Lit.Bur.Gap.size_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:40:23.76273+00:00
-- url     : https://prove2.me/submissions/d63593c2-10a8-4b67-8149-b1565ac19e06

import Mathlib
import Definitions.hex_c0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelModelsOfFunctoriality
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open Formalism.IndefR.Mult IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.Gap
namespace UpperTheory.Lit.Bur.Gap
theorem _root_.solution {k m r : ℕ} (hr : r + 1 = k + m) (hk : m + 3 ≤ k) (hm : 44 ≤ m) {Den Del : ℝ}
    (hDel : (k : ℝ) * (m : ℝ) ^ 10 ≤ Del) (hDen : (k : ℝ) * ((k : ℝ) * (4 * Del)) ≤ Den) :
    120 * ((r + m * (r + 6) : ℕ) : ℝ) ^ 3 ≤ 12 * Den / m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h1 : r + m * (r + 6) ≤ 6 * m * k := by
    have a1 : r + 6 ≤ 3 * k := by omega
    have a2 : m * (r + 6) ≤ m * (3 * k) := Nat.mul_le_mul_left _ a1
    have a3 : 3 * k ≤ m * (3 * k) := Nat.le_mul_of_pos_left _ (by omega)
    have e : 6 * m * k = m * (3 * k) + m * (3 * k) := by ring
    omega
  have h2 : ((r + m * (r + 6) : ℕ) : ℝ) ≤ 6 * m * k := by exact_mod_cast h1
  have h3 : ((r + m * (r + 6) : ℕ) : ℝ) ^ 3 ≤ (6 * m * k) ^ 3 := pow_le_pow_left₀ (by positivity) h2 3
  have h4 : (44 : ℝ) ≤ m := by exact_mod_cast hm
  have h5 : (44 : ℝ) ^ 6 ≤ (m : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) h4 6
  rw [le_div_iff₀ hm0]
  have h6 : (k : ℝ) * ((k : ℝ) * (4 * ((k : ℝ) * (m : ℝ) ^ 10))) ≤ Den := by
    refine le_trans ?_ hDen
    have : (k : ℝ) * (k : ℝ) ≥ 0 := by positivity
    nlinarith
  have h7 : 0 ≤ (k : ℝ) ^ 3 * (m : ℝ) ^ 4 := by positivity
  have h8 : (0 : ℝ) ≤ ((m : ℝ) ^ 6 - 540) * ((k : ℝ) ^ 3 * (m : ℝ) ^ 4) :=
    mul_nonneg (by nlinarith) h7
  have h9 : 120 * ((r + m * (r + 6) : ℕ) : ℝ) ^ 3 * m ≤ 120 * (6 * m * k) ^ 3 * m := by
    exact mul_le_mul_of_nonneg_right (by linarith) hm0.le
  nlinarith
end UpperTheory.Lit.Bur.Gap
