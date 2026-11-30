-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.variation_bound_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:55:29.540348+00:00
-- url     : https://prove2.me/submissions/11ee50b6-6281-4b90-9e81-538ce80eb762

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_f0.hex_05.Thm_Formalism_BasicNotions_Ranks_k_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
open scoped ENNReal
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY C : ℝ) (h : VandermondeVariationExplicitBound D sc C0 CY)
    (hR : ∀ Δ w, DataB D sc C0 Δ w → RowsA D sc CY Δ) (hC : 3 ≤ C) : VandermondeVariationBound D sc C0 C := by
  intro Δ w hB
  obtain ⟨h1, h2⟩ := h Δ w ⟨hB, hR Δ w hB⟩
  have hk : (5 : ℝ) ≤ D.R.k := by exact_mod_cast D.R.k_ge
  have hl : 1 ≤ Real.log D.R.k := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hkl : 5 ≤ (D.R.k : ℝ) * Real.log D.R.k := by nlinarith
  refine ⟨fun u u' ρ => le_trans (h1 u u' ρ) ?_, fun u u' => le_trans (h2 u u') ?_⟩
  · have : 3 * ((D.R.k : ℝ) * Real.log D.R.k) ≤ C * ((D.R.k : ℝ) * Real.log D.R.k) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    nlinarith
  · have h3 : 2 / (D.R.k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have : 3 * Real.log D.R.k ≤ C * Real.log D.R.k := mul_le_mul_of_nonneg_right hC (by linarith)
    linarith
end Formalism.MainNotions.StandardLattice
