-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.szf_BB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:28.455134+00:00
-- url     : https://prove2.me/submissions/650182ce-ae6d-4d14-ae71-d589171920f7

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_9b.hex_bb.Thm_Formalism_MainNotions_BridgeLemma_szf_sup
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C4 : ℝ}
    (hh : LocalBesselAndTopKernel.hyp D large₂ C0 C' Cl Cg cb Cu cT CT) (h2e : LocalBesselAndTopKernel.BesselBoundOneSlotDifference D C4)
    (u u' : D.what₂.Word) (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ D.R.k - 2)
    (hne : ∀ τ, uOne D u τ (l + 1) ≠ uOne D u' τ (l + 1)) (x : D.what₂.Tau → LocalDataRealPlace D) (hx : IsLocC D u u' l x)
    (n4 : ℕ) (hn4 : C4 ≤ n4) (hI : 5 / 2 ≤ (D.s.Del : ℝ) / 2) (hN3' : 5 / 2 ≤ NA D ^ 3)
    (hN3 : NA D ^ 3 ≤ (D.s.Del : ℝ) / 2) :
    (∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a (x τ).b) ≤
        1 * tV D u u' τ * Real.sqrt ((D.R.k ^ (2 * n4) : ℕ) : ℝ)) ∧
    (∀ τ, 0 < gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ∧
      gg D ^ D.R.m * supBe D D.host.ka (Tr D u) (Tr D u') (x τ) (Set.Icc (x τ).a1 (x τ).b1) ≤
        1 * tV D u u' τ * Real.sqrt ((D.R.k ^ (2 * n4) : ℕ) : ℝ) * Real.sqrt (NA D ^ 3 / D.s.Del)) := by
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D
  have hk1 : (1 : ℝ) ≤ D.R.k := by linarith
  have hDel0 : (0 : ℝ) < D.s.Del := by exact_mod_cast D.s.Del_pos
  have hX4 : (0 : ℝ) ≤ (D.R.k : ℝ) ^ n4 := by positivity
  have hcast : ((D.R.k ^ (2 * n4) : ℕ) : ℝ) = ((D.R.k : ℝ) ^ n4) ^ 2 := by push_cast; ring
  have hsq : Real.sqrt ((D.R.k ^ (2 * n4) : ℕ) : ℝ) = (D.R.k : ℝ) ^ n4 := by
    rw [hcast, Real.sqrt_sq hX4]
  have hkC4 : (D.R.k : ℝ) ^ C4 ≤ (D.R.k : ℝ) ^ n4 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hk1 hn4
  have ht0 : ∀ τ, 0 ≤ tV D u u' τ := fun τ => Real.sqrt_nonneg _
  constructor
  · intro τ
    have h := szf_sup hh h2e u u' l hl1 hl2 τ (hne τ) (x τ) (hx.1 τ).1 (hx.1 τ).2.1 (hx.1 τ).2.2
      ((D.s.Del : ℝ) / 2) hI le_rfl
    rw [← (hx.2 τ).1, ← (hx.2 τ).2.1] at h
    refine ⟨h.1, le_trans h.2 ?_⟩
    rw [hsq, one_mul]
    have e1 : Real.sqrt ((D.s.Del : ℝ) / 2 / D.s.Del) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hDel0]; linarith
    calc tV D u u' τ * (D.R.k : ℝ) ^ C4 * Real.sqrt ((D.s.Del : ℝ) / 2 / D.s.Del)
        ≤ tV D u u' τ * (D.R.k : ℝ) ^ n4 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hkC4 (ht0 τ)) e1 (Real.sqrt_nonneg _) (mul_nonneg (ht0 τ) hX4)
      _ = _ := by ring
  · intro τ
    have h := szf_sup hh h2e u u' l hl1 hl2 τ (hne τ) (x τ) (hx.1 τ).1 (hx.1 τ).2.1 (hx.1 τ).2.2
      (NA D ^ 3) hN3' hN3
    rw [← (hx.2 τ).2.2.1, ← (hx.2 τ).2.2.2] at h
    refine ⟨h.1, le_trans h.2 ?_⟩
    rw [hsq, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkC4 (ht0 τ)) (Real.sqrt_nonneg _)
end Formalism.MainNotions.BridgeLemma
