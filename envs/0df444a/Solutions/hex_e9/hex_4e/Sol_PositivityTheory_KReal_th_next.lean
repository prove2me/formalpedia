-- Prove2me | solution 1 for PositivityTheory.KReal.th_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:51:30.826489+00:00
-- url     : https://prove2.me/submissions/0f1b0f8a-b82d-4df8-bbce-1bfffbcb3b47

import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Definitions.hex_03.hex_db.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreSplit
import Theorems.hex_11.hex_70.Thm_PositivityTheory_KReal_minusPart_small
import Theorems.hex_85.hex_48.Thm_PositivityTheory_KReal_charSplit
import Theorems.hex_a0.hex_b8.Thm_PositivityTheory_KReal_th_small
import Theorems.hex_12.hex_7b.Thm_PositivityTheory_KReal_th_plus1
import Theorems.hex_4a.hex_1f.Thm_PI_FHS_minusPart_of_mem
import Theorems.hex_64.hex_2b.Thm_PositivityTheory_KReal_harmonic_stable_first_action
import Theorems.hex_7c.hex_46.Thm_PositivityTheory_KReal_homogeneous_stable_first_action
import Theorems.hex_60.hex_42.Thm_harmonicSplitting_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (c : ℂ) (c0 : ℚ) (hc : c = c0) (d0 : ℕ)
    (hd : (d0 : ℚ) = degW (cPair r s) (fun _ : Ix p q => c0)) :
    (homog (Ix p q × Ix r s) (d0 + 2)).map (thMkC p q r s c) ≤
      (harm1 p q r s ⊓ polChi p q r s c ⊓ homog (Ix p q × Ix r s) (d0 + 2)).map (thMkC p q r s c) := by
  have hs := harmonicSplitting_holds p q r s true false rfl d0
  have hR : (Submodule.span ℂ (raised p q r s true false d0)).map (thMkC p q r s c) = ⊥ := by
    rw [Submodule.map_span, Submodule.span_eq_bot]
    rintro _ ⟨_, ⟨Q, hQ, (⟨-, Z, hZ, rfl⟩ | ⟨h, -⟩)⟩, rfl⟩
    · rw [th_plus1 c hZ, neg_eq_zero]
      rcases lt_or_ge d0 2 with h2 | h2
      · rw [minusPart_small _ h2 hQ, map_zero]
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' h2
        rw [PI.FHS.minusPart_of_mem hQ]
        refine th_small c c0 hc e ?_ (homogeneousComponent_mem e _)
        rw [← hd]
        push_cast
        linarith
    · exact absurd h (by simp)
  have hK : KSt (units (fockAct1 p q r s)) (homog (Ix p q × Ix r s) (d0 + 2) ⊓ harm1 p q r s) :=
    fun a b hab x hx => ⟨homogeneous_stable_first_action _ a b hab x hx.1, harmonic_stable_first_action a b hab x hx.2⟩
  have h1 := charSplit c c0 hc (d0 + 2) _ inf_le_left hK
  conv_lhs => rw [hs]
  rw [Submodule.map_sup, hR, sup_bot_eq]
  refine h1.trans (Submodule.map_mono ?_)
  rintro x ⟨⟨a, b⟩, e⟩
  exact ⟨⟨b, e⟩, a⟩
end PositivityTheory.KReal
