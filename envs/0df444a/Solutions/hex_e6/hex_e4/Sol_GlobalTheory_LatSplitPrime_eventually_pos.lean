-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.eventually_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:08:52.840058+00:00
-- url     : https://prove2.me/submissions/2bf7e114-bb0c-4c19-a038-f01a28ba6907

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution (A B C : ℝ) (hC : 0 < C) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ t : ℕ in Filter.atTop, 0 < A + ((q * t : ℕ) : ℝ) * B + ((q * t : ℕ) : ℝ) ^ 2 * C := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((|A| + |B|) / C)
  rw [div_lt_iff₀ hC] at hT
  filter_upwards [Filter.eventually_ge_atTop (T + 1)] with t ht
  have h1 : ((T + 1 : ℕ) : ℝ) ≤ ((q * t : ℕ) : ℝ) := by
    exact_mod_cast ht.trans (Nat.le_mul_of_pos_left t hq)
  generalize ((q * t : ℕ) : ℝ) = s at h1
  push_cast at h1
  have h2 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h3 : |A| + |B| < s * C := by nlinarith
  have h4 := neg_abs_le A
  have h5 := neg_abs_le B
  have h6 := abs_nonneg A
  have h7 : s * (|A| + |B|) < s * (s * C) := mul_lt_mul_of_pos_left h3 (by linarith)
  nlinarith
end GlobalTheory.LatSplitPrime
