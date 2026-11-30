-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.part_five_count_of_explicit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:29.670135+00:00
-- url     : https://prove2.me/submissions/ef6f1d0d-8e23-4999-bce6-596e3ef9227d

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Theorems.hex_2d.hex_1b.Thm_Formalism_MainNotions_StandardLattice_scale_one_le_L
import Theorems.hex_97.hex_63.Thm_Formalism_MainNotions_StandardLattice_lowB_le_lowS
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY C : ℝ) (h5 : Conclusion5Sharp D sc C0 CY) (h : VandermondeCountExplicit D sc C0 CY)
    (hR : ∀ Δ w, DataB D sc C0 Δ w → RowsA D sc CY Δ) (hC : 11 ≤ C) (hC' : 16 + 3 * CY ≤ C) :
    TorusPairsWithVariant D sc C0 C := by
  intro Δ w hB Γ hΓ u hT1 hT2
  have hA : DataA D sc C0 CY Δ w := ⟨hB, hR Δ w hB⟩
  have hL := scale_one_le_L sc
  have hfk : D.R.f ≤ 2 ^ (D.R.k - 1) := by
    have h1 : D.R.f ≤ D.R.k := D.R.f_le_k
    have h2 : D.R.k - 1 < 2 ^ (D.R.k - 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨⟨a1, a2⟩, b, c, -⟩ := h Δ w hA Γ hΓ u (D.mem u).A.T_prime.two_le hfk hT1 hT2
  have hm : (44 : ℝ) ≤ D.R.m := by exact_mod_cast hA.2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · set D' := DstarD D * Γ ^ (-(2 : ℝ)) with hD'
    set dM := duStarU D u * (((D.mem u).A.T : ℝ) ^ D.R.k - 1) ^ D.R.f with hdM
    have he : (1 : ℝ) < Real.exp 1 := by have := Real.add_one_lt_exp (one_ne_zero); linarith
    have hD0 : 0 ≤ D' := by nlinarith
    rcases hD0.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, Real.log_zero, abs_zero]; linarith
    · have r1 : 1 / 2 ≤ dM / D' := by rw [le_div_iff₀ h0]; linarith
      have r2 : dM / D' ≤ Real.exp 1 := by rw [div_le_iff₀ h0]; exact a2
      have l1 : Real.log (1 / 2) ≤ Real.log (dM / D') := Real.log_le_log (by norm_num) r1
      have l2 : Real.log (dM / D') ≤ 1 := by
        have := Real.log_le_log (by linarith) r2
        rwa [Real.log_exp] at this
      have l3 : -1 ≤ Real.log (1 / 2 : ℝ) := by
        rw [one_div, Real.log_inv]
        have := Real.log_two_lt_d9
        linarith
      rw [abs_le]
      constructor <;> linarith
  · have h2 := (h5 Δ w hA u).2
    have hmL : 1 ≤ (D.R.m : ℝ) * sc.L := by nlinarith
    have : (16 + 3 * CY) * (D.R.m * sc.L) ≤ C * (D.R.m * sc.L) :=
      mul_le_mul_of_nonneg_right hC' (by linarith)
    nlinarith
  · have := lowB_le_lowS D sc C w hC
    linarith
end Formalism.MainNotions.StandardLattice
