-- Prove2me | solution 1 for GlobalTheory.Amp.RConj.inv_upper_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:27:42.258292+00:00
-- url     : https://prove2.me/submissions/e149e1c4-b1a1-401a-afa0-fb2c715de56b

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_c6.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousUpperOff
import Definitions.hex_0a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MapConjLebesgueCommonStabilizerNormalForm
import Theorems.hex_45.hex_ae.Thm_GlobalTheory_Amp_RConj_isUnit_upper
import Theorems.hex_1e.hex_33.Thm_GlobalTheory_Amp_RConj_inv_upper_gt
import Theorems.hex_ce.hex_69.Thm_GlobalTheory_Amp_RConj_inv_upper_diag
import Theorems.hex_30.hex_8d.Thm_GlobalTheory_Amp_USplit_upper_diag
import Theorems.hex_cd.hex_7e.Thm_GlobalTheory_Amp_USplit_upper_of_gt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.RConj
open GlobalTheory.Amp.Rad GlobalTheory.Amp.USplit
variable {k r : ℕ}
namespace GlobalTheory.Amp.RConj
theorem _root_.solution (x : UT r → ℂ) {a b : Fin r} (h : a < b) :
    -(upper x)⁻¹ a b - upper x a b = ∑ c, if a < c ∧ c < b then upper x a c * (upper x)⁻¹ c b else 0 := by
  have h0 : (upper x * (upper x)⁻¹) a b = 0 := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_upper x)]
    exact Matrix.one_apply_ne (ne_of_lt h)
  rw [Matrix.mul_apply] at h0
  have hterm : ∀ c, upper x a c * (upper x)⁻¹ c b =
      ((if c = a then (upper x)⁻¹ a b else 0) + (if c = b then upper x a b else 0)) +
        (if a < c ∧ c < b then upper x a c * (upper x)⁻¹ c b else 0) := by
    intro c
    rcases lt_trichotomy c a with hca | hca | hac
    · have n1 : ¬ (a < c ∧ c < b) := fun hh => absurd (hh.1.trans hca) (lt_irrefl _)
      rw [upper_of_gt x hca, zero_mul, if_neg (ne_of_lt hca), if_neg (ne_of_lt (hca.trans h)), if_neg n1]
      ring
    · have n1 : ¬ (a < c ∧ c < b) := fun hh => absurd hh.1 (by rw [hca]; exact lt_irrefl _)
      have n2 : c ≠ b := by rw [hca]; exact ne_of_lt h
      rw [if_pos hca, if_neg n2, if_neg n1, hca, upper_diag, one_mul]
      ring
    · rcases lt_trichotomy c b with hcb | hcb | hbc
      · rw [if_neg (ne_of_gt hac), if_neg (ne_of_lt hcb), if_pos ⟨hac, hcb⟩]
        ring
      · have n1 : ¬ (a < c ∧ c < b) := fun hh => absurd hh.2 (by rw [hcb]; exact lt_irrefl _)
        rw [if_neg (ne_of_gt hac), if_pos hcb, if_neg n1, hcb, inv_upper_diag, mul_one]
        ring
      · have n1 : ¬ (a < c ∧ c < b) := fun hh => absurd (hh.2.trans hbc) (lt_irrefl _)
        rw [inv_upper_gt x hbc, mul_zero, if_neg (ne_of_gt hac), if_neg (ne_of_gt hbc), if_neg n1]
        ring
  rw [Finset.sum_congr rfl (fun c _ => hterm c), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)] at h0
  linear_combination -h0
end GlobalTheory.Amp.RConj
