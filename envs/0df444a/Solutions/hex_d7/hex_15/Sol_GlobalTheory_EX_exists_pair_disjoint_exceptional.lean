-- Prove2me | solution 1 for GlobalTheory.EX.exists_pair_disjoint_exceptional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:58:07.603339+00:00
-- url     : https://prove2.me/submissions/14d6afc9-11d9-48a7-954f-0a61164f2646

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Definitions.hex_71.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScale
import Definitions.hex_d6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivLeRpowThreeQuarters
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTwoLargeNormOnePrimes
import Theorems.hex_aa.hex_e6.Thm_GlobalTheory_EX_excluded_count_lt
import Theorems.hex_9d.hex_a5.Thm_GlobalTheory_choice_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution {Y : ℝ} {r : ℕ} (hY : 2 ≤ Y) (hr : 1 ≤ r)
    (h : 20 * (r : ℝ) ^ 3 < Y ^ ((3 : ℝ) / 20)) (G : Finset ℕ) (hG : ∀ g ∈ G, Y ≤ g ∧ (g : ℝ) ≤ 2 * Y)
    (hc : Y ^ ((9 : ℝ) / 10) ≤ G.card) :
    ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ Disjoint (Formalism.CyclotomicNorms.BB r a) (Formalism.CyclotomicNorms.BB r b) := by
  have hpos : 0 < Y ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos (by linarith) _
  have hne : G.Nonempty := Finset.card_pos.1 (by exact_mod_cast hpos.trans_le hc)
  obtain ⟨a, ha⟩ := hne
  have hex : ∃ b ∈ G, ¬ (Formalism.CyclotomicNorms.BB r b ∩ Formalism.CyclotomicNorms.BB r a).Nonempty := by
    by_contra hcon
    push Not at hcon
    have h1 := GlobalTheory.choice_count Y r a hY hr (hG a ha).1 (hG a ha).2 G
      (fun g hg => ⟨(hG g hg).1, (hG g hg).2, hcon g hg⟩)
    have h2 := excluded_count_lt (Y := Y) (r := r) (by linarith) (by exact_mod_cast hr) h
    linarith
  obtain ⟨b, hb, hab⟩ := hex
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · rintro rfl
    exact hab ⟨a, Or.inl rfl, Or.inl rfl⟩
  · rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
    exact Set.not_nonempty_iff_eq_empty.1 hab
end GlobalTheory.EX
