-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.restSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:52:02.68949+00:00
-- url     : https://prove2.me/submissions/14ade3d2-cc4d-4bab-9046-ce1a609b912a

import Definitions.hex_ac.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_RestSpec
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Theorems.hex_a4.hex_af.Thm_Formalism_MainNotions_NormalSetCounting_mlOf_ll
import Theorems.hex_89.hex_71.Thm_Formalism_MainNotions_NormalSetCounting_mlOf_lab
import Theorems.hex_ff.hex_f6.Thm_Formalism_MainNotions_NormalSetCounting_mlOf_wc
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_5c.hex_3d.Thm_Formalism_MainNotions_NormalSetCounting_tl_surj
import Theorems.hex_4c.hex_22.Thm_Formalism_MainNotions_Proposition5Numerics_dg_frame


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
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TraceSpectra
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution : RestSpec := by
  intro n' r _ _ Fr L₁ N₁ hV J _ nL hnL j y hy
  have hr : 1 ≤ r := NeZero.one_le
  by_cases hW : Fr.IsW (segZ j) y
  · have hy' := hy
    unfold Frames.letters at hy'
    rw [Finset.mem_filter, Finset.mem_Icc] at hy'
    obtain ⟨i', hi', hti⟩ := dg_frame hV (segZ j - 1) y hy'.2 hy'.1.1 (r - 1) (by omega) hW
    have e : r - 1 - (r - 1 - i') = i' := by omega
    have hy2 : y = Fr.fr (segZ j - 1) (r - 1 - (⟨r - 1 - i', by omega⟩ : Fin r).val) := by
      show y = Fr.fr (segZ j - 1) (r - 1 - (r - 1 - i'))
      rw [e, hti]
    refine Or.inr (Or.inr ⟨⟨r - 1 - i', by omega⟩, hy2, ?_⟩)
    rw [hy2]
    exact mlOf_wc hV hnL j _
  · obtain ⟨s, hs⟩ := tl_surj (nL := nL) hV hnL j y hy hW
    rcases s with l | m
    · have hs' : llPos Fr (segZ j) l.val = y := hs
      refine Or.inl ⟨l, hs'.symm, ?_⟩
      rw [← hs']
      exact mlOf_ll hnL j l
    · have hs' : Fr.fr (segZ j) (r - 1 - m.val) = y := hs
      refine Or.inr (Or.inl ⟨m, hs'.symm, ?_⟩)
      rw [← hs']
      exact mlOf_lab hV hnL j m
end Formalism.MainNotions.NormalSetCounting
