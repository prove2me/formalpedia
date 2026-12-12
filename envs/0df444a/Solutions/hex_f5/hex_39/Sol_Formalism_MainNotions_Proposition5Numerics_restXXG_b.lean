-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.restXXG_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:15.608181+00:00
-- url     : https://prove2.me/submissions/401316cc-1da0-4ebd-afe6-069a16b34d23

import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
import Definitions.hex_17.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembXXb
import Theorems.hex_0b.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_cond_at
import Theorems.hex_b7.hex_af.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_deg_mul
import Theorems.hex_76.hex_4b.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_exists_posU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open XXb
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution : RestXXG := by
  intro p _ n' r K _ _ _ O _ _ _ S Fr TT L₁ L₂ N₁ G' deg d Y cP hM J _ Dt dPl dNo ka hT δ j A B hPl hNo
  have hV := hM.frames.2.1
  have hr1 : 1 ≤ r := by have := hM.two_le_r; omega
  have hnL := hT.1.2.1
  have hdeg : ∀ mm ∈ (plEmb O r K A * nmEmb O r K B).support, ∀ x,
      ∑ c : Fin (r + K), mm (x, c) = δ (j, x) + dNoOf p O Fr Dt dNo (j, x) ∧
      ordDeg mm x ≤ δ (j, x) + dNoOf p O Fr Dt dNo (j, x) := by
    intro mm hmm x
    obtain ⟨ua, hua, ub, hub, h⟩ := deg_mul A B mm hmm
    have e1 : ∑ c : Fin r, mm (x, Fin.castAdd K c) = δ (j, x) := by
      rw [← hPl.2.1 ua hua x]
      exact Finset.sum_congr rfl fun c _ => (h x).1 c
    have e2 : ∑ c : Fin K, mm (x, Fin.natAdd r c) = dNoOf p O Fr Dt dNo (j, x) := by
      rw [← hNo.2.1 ub hub x]
      exact Finset.sum_congr rfl fun c _ => (h x).2 c
    refine ⟨by rw [Fin.sum_univ_add, e1, e2], ?_⟩
    unfold ordDeg
    split_ifs
    · rw [e2]; omega
    · rw [e1]; omega
  refine ⟨?_, ?_⟩
  · unfold XX'
    refine Submodule.mem_inf.2 ⟨Submodule.subset_span ⟨A, B, Mx p O Fr cP Dt ka j, hPl.1, hNo.1, ?_, rfl⟩, ?_⟩
    · intro x hx hW
      obtain ⟨u, hu, rfl⟩ := exists_posU hV hr1 (segZ j) (Dt.nL j) (hnL j) x hx hW
      exact cond_at p O Fr deg Y N₁ G' cP Dt dNo ka hM hnL δ j A B hPl hNo u hu hx hW
    · rw [mem_restrictSupport_iff]
      intro mm hmm x _ _
      show (ordDeg mm x : ℝ) ≤ ((δ (j, x) + dNoOf p O Fr Dt dNo (j, x) : ℕ) : ℝ)
      exact Nat.cast_le.2 (hdeg mm hmm x).2
  · rw [mem_restrictSupport_iff]
    intro mm hmm x _
    exact (hdeg mm hmm x).1
end Formalism.MainNotions.Proposition5Numerics
