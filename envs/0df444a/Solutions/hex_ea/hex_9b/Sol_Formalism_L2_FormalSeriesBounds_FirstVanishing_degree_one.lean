-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FirstVanishing.degree_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:19:16.909958+00:00
-- url     : https://prove2.me/submissions/bc63a6e5-0134-42c3-8b97-a81e112289f1

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_29.hex_74.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffLMulCvFrob
import Theorems.hex_61.hex_dc.Thm_Formalism_L2_FormalSeriesBounds_Agr_symm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.FirstVanishing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C}
namespace Formalism.L2.FormalSeriesBounds.FirstVanishing
theorem _root_.solution {σ : Type} {ν : σ →₀ ℕ} (h : ν.degree = 1) : ∃ s, ν = Finsupp.single s 1 := by
  classical
  have hsum : ν.degree = ∑ t ∈ ν.support, ν t := rfl
  obtain ⟨s, hs⟩ : ∃ s, ν s ≠ 0 := by
    by_contra hall
    push_neg at hall
    have h0 : ν = 0 := Finsupp.ext hall
    rw [h0] at h
    simp at h
  have hmem : s ∈ ν.support := Finsupp.mem_support_iff.mpr hs
  have htot := Finset.add_sum_erase ν.support (fun t => ν t) hmem
  rw [← hsum, h] at htot
  have hs1 : ν s = 1 := by omega
  have hrest0 : ∑ t ∈ ν.support.erase s, ν t = 0 := by omega
  have hrest : ∀ t, t ≠ s → ν t = 0 := by
    intro t ht
    by_cases htm : t ∈ ν.support
    · exact (Finset.sum_eq_zero_iff.mp hrest0) t (Finset.mem_erase.mpr ⟨ht, htm⟩)
    · by_contra hne
      exact htm (Finsupp.mem_support_iff.mpr hne)
  refine ⟨s, ?_⟩
  ext t
  by_cases ht : t = s
  · subst ht
    simp [hs1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm ht), hrest t ht]
end Formalism.L2.FormalSeriesBounds.FirstVanishing
