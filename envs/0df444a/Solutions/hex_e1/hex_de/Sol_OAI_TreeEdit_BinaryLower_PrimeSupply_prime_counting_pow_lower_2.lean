-- Prove2me | solution 2 for OAI.TreeEdit.BinaryLower.PrimeSupply.prime_counting_pow_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-19T20:30:12.304345+00:00
-- url     : https://prove2.me/submissions/ace70d46-23cb-446a-9dc2-6fc2be14140f

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/BinaryEdit/PrimeSupply.lean:L35-L80
-- (upload_full_project.md Phase 4): solution for node OAI.TreeEdit.BinaryLower.PrimeSupply.prime_counting_pow_lower. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_ef.hex_07.Def_BinaryEditLower
import Definitions.hex_50.hex_ad.Def_OAI_Combinatorics_TreeEdit_Model__BinaryEditLower
import Definitions.hex_49.hex_05.Def_OAI_Combinatorics_BinaryEdit_Model
import Definitions.hex_d7.hex_55.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeWords
import Definitions.hex_8b.hex_a4.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeGeometry
import Definitions.hex_ec.hex_e8.Def_OAI_Combinatorics_BinaryEdit_FiniteVectors
import Definitions.hex_a1.hex_d9.Def_OAI_Combinatorics_BinaryEdit_FiniteVectorRestrictions
import Definitions.hex_f5.hex_fe.Def_OAI_Combinatorics_BinaryEdit_WordFinite
import Definitions.hex_78.hex_e7.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeInstantiation
import Definitions.hex_93.hex_15.Def_OAI_Combinatorics_BinaryEdit_FiniteTreeTags
import Definitions.hex_46.hex_87.Def_OAI_Combinatorics_BinaryEdit_TaggedGaps
import Definitions.hex_3d.hex_90.Def_OAI_Combinatorics_BinaryEdit_TaggedNonsplit
import Definitions.hex_1f.hex_7f.Def_OAI_Combinatorics_TreeEdit_EditMetric__BinaryEditLower
import Definitions.hex_3f.hex_08.Def_OAI_Combinatorics_TreeEdit_Alignments__BinaryEditLower
import Definitions.hex_45.hex_6d.Def_OAI_Combinatorics_BinaryEdit_LCS
import Definitions.hex_72.hex_6c.Def_OAI_Combinatorics_BinaryEdit_TaggedExtraction
import Definitions.hex_b4.hex_5f.Def_OAI_Combinatorics_BinaryEdit_BlockExtraction
import Definitions.hex_40.hex_0f.Def_OAI_Combinatorics_BinaryEdit_TaggedRowLCS
import Definitions.hex_83.hex_7a.Def_OAI_Combinatorics_BinaryEdit_FiniteSeparation
import Definitions.hex_a2.hex_d7.Def_OAI_Combinatorics_BinaryEdit_Branching
import Definitions.hex_86.hex_e0.Def_OAI_Combinatorics_BinaryEdit_FiniteActivityBridge
import Definitions.hex_a7.hex_fc.Def_OAI_Combinatorics_BinaryEdit_FiniteFourier
import Definitions.hex_b8.hex_ac.Def_OAI_Combinatorics_BinaryEdit_ScalarCutsBool
import Definitions.hex_73.hex_b2.Def_OAI_Combinatorics_BinaryEdit_FiniteCoordinates
import Definitions.hex_bd.hex_e2.Def_OAI_Combinatorics_BinaryEdit_FiniteWordDetection
import Definitions.hex_99.hex_0f.Def_OAI_Combinatorics_BinaryEdit_CheapTranslations
import Definitions.hex_50.hex_79.Def_OAI_Combinatorics_BinaryEdit_Distortion
import Definitions.hex_5e.hex_5a.Def_OAI_Combinatorics_BinaryEdit_EditMetric
import Definitions.hex_a1.hex_63.Def_OAI_Combinatorics_BinaryEdit_ParameterImage
import Definitions.hex_d4.hex_a1.Def_OAI_Combinatorics_BinaryEdit_FiniteParameters
import Definitions.hex_8a.hex_ca.Def_OAI_Combinatorics_BinaryEdit_EncodedImage
import Definitions.hex_0c.hex_43.Def_OAI_Combinatorics_BinaryEdit_FiniteFamilyTransfer
import Theorems.hex_f1.hex_17.Thm_OAI_TreeEdit_BinaryLower_PrimeSupply_prime_counting_lower

-- ---- from OAI.Combinatorics.BinaryEdit.PrimeSupply ----
namespace OAI

open Filter Finset
open scoped Topology

namespace TreeEdit.BinaryLower.PrimeSupply

/-- At polynomial arguments, the prime count eventually dominates twice the
preceding power. This is a convenient intermediate form for interval counts. -/
theorem prime_counting_pow_lower (e : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      2 * k ^ e ≤ Nat.primeCounting (k ^ (e + 1)) := by
  obtain ⟨c, hc, x₀, hmain⟩ := prime_counting_lower
  have hden : 0 < 2 * ((e + 1 : ℕ) : ℝ) := by positivity
  have hsmall := Real.isLittleO_log_id_atTop.bound (div_pos hc hden)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max 2 (max x₀ a))
  refine ⟨k₀, ?_⟩
  intro k hk
  have hkcast : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
  have hklarge : max 2 (max x₀ a) ≤ (k : ℝ) := le_trans hk₀.le hkcast
  have hk2 : (2 : ℝ) ≤ k := le_trans (le_max_left _ _) hklarge
  have hkx : x₀ ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hklarge
  have hka : a ≤ (k : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hklarge
  have hkzero : (0 : ℝ) ≤ k := by positivity
  have hbound := ha (k : ℝ) hka
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hkzero] at hbound
  have hlogbound : Real.log (k : ℝ) ≤
      c / (2 * ((e + 1 : ℕ) : ℝ)) * k := (le_abs_self _).trans hbound
  have hscaled : Real.log (k : ℝ) * (2 * ((e + 1 : ℕ) : ℝ)) ≤ c * k := by
    apply (le_div_iff₀ hden).mp
    simpa only [div_mul_eq_mul_div] using hlogbound
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (e + 1) :=
    le_self_pow₀ (by linarith) (by omega)
  have hcount := hmain ((k : ℝ) ^ (e + 1)) (hkx.trans hkpow)
  have hlogpos : 0 < Real.log ((k : ℝ) ^ (e + 1)) :=
    Real.log_pos (one_lt_pow₀ (by linarith) (by omega))
  have hcompare : 2 * (k : ℝ) ^ e ≤ c * (k : ℝ) ^ (e + 1) /
      Real.log ((k : ℝ) ^ (e + 1)) := by
    apply (le_div_iff₀ hlogpos).mpr
    calc
      2 * (k : ℝ) ^ e * Real.log ((k : ℝ) ^ (e + 1)) =
          (k : ℝ) ^ e * (Real.log (k : ℝ) * (2 * ((e + 1 : ℕ) : ℝ))) := by
        rw [Real.log_pow]
        ring
      _ ≤ (k : ℝ) ^ e * (c * k) :=
        mul_le_mul_of_nonneg_left hscaled (by positivity)
      _ = c * (k : ℝ) ^ (e + 1) := by rw [pow_succ]; ring
  have hreal := hcompare.trans hcount
  norm_cast at hreal
  simpa only [Nat.floor_natCast] using hreal

end TreeEdit.BinaryLower.PrimeSupply

end OAI

-- ---- platform node ----
open OAI OAI.TreeEdit OAI.TreeEdit.BinaryLower OAI.TreeEdit.BinaryLower.PrimeSupply
open Filter Finset
open scoped Topology


theorem solution : type_of% @_root_.OAI.TreeEdit.BinaryLower.PrimeSupply.prime_counting_pow_lower := @_root_.OAI.TreeEdit.BinaryLower.PrimeSupply.prime_counting_pow_lower
