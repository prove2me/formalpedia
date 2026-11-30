-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.restCountLow_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:08:03.785613+00:00
-- url     : https://prove2.me/submissions/d9f9fb6b-5682-4371-960d-2185c35160cf

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Theorems.hex_84.hex_17.Thm_Formalism_MainNotions_ColumnSystems_Pf_countLow_of
import Theorems.hex_e0.hex_9d.Thm_Formalism_MainNotions_ColumnSystems_Pf_threshold_standard_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
section Data
variable {s r : ℕ} (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ)
end Data
private theorem transported_and {P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (hP : TransportedAlt P) (hQ : TransportedAlt Q) :
    TransportedAlt fun a b c d e f g i j l => P a b c d e f g i j l ∧ Q a b c d e f g i j l := by
  unfold TransportedAlt at hP hQ ⊢
  intro Cc hCc
  obtain ⟨T0, hT0, hP1⟩ := hP Cc hCc
  obtain ⟨U0, _, hQ1⟩ := hQ Cc hCc
  refine ⟨max T0 U0, lt_max_of_lt_left hT0, fun C0 hC0 => ?_⟩
  obtain ⟨T1, hT1, hP2⟩ := hP1 C0 (le_trans (le_max_left _ _) hC0)
  obtain ⟨U1, _, hQ2⟩ := hQ1 C0 (le_trans (le_max_right _ _) hC0)
  refine ⟨max T1 U1, lt_max_of_lt_left hT1, fun CE1 CE2 Cm e1 e2 e3 => ?_⟩
  obtain ⟨T2, hT2, hP3⟩ := hP2 CE1 CE2 Cm (le_trans (le_max_left _ _) e1)
    (le_trans (le_max_left _ _) e2) (le_trans (le_max_left _ _) e3)
  obtain ⟨U2, _, hQ3⟩ := hQ2 CE1 CE2 Cm (le_trans (le_max_right _ _) e1)
    (le_trans (le_max_right _ _) e2) (le_trans (le_max_right _ _) e3)
  refine ⟨max T2 U2, lt_max_of_lt_left hT2, fun CYb Cde Ck CD Cb f1 f2 f3 f4 f5 => ⟨?_, ?_⟩⟩
  · exact hP3 CYb Cde Ck CD Cb (le_trans (le_max_left _ _) f1) (le_trans (le_max_left _ _) f2)
      (le_trans (le_max_left _ _) f3) (le_trans (le_max_left _ _) f4) (le_trans (le_max_left _ _) f5)
  · exact hQ3 CYb Cde Ck CD Cb (le_trans (le_max_right _ _) f1) (le_trans (le_max_right _ _) f2)
      (le_trans (le_max_right _ _) f3) (le_trans (le_max_right _ _) f4) (le_trans (le_max_right _ _) f5)
private theorem transported_of_imp {P Q : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (h : ∀ a b c d e f g i j l, P a b c d e f g i j l → Q a b c d e f g i j l) (hP : TransportedAlt P) : TransportedAlt Q := by
  unfold TransportedAlt at hP ⊢
  intro Cc hCc
  obtain ⟨T0, hT0, h1⟩ := hP Cc hCc
  refine ⟨T0, hT0, fun C0 hC0 => ?_⟩
  obtain ⟨T1, hT1, h2⟩ := h1 C0 hC0
  refine ⟨T1, hT1, fun CE1 CE2 Cm e1 e2 e3 => ?_⟩
  obtain ⟨T2, hT2, h3⟩ := h2 CE1 CE2 Cm e1 e2 e3
  exact ⟨T2, hT2, fun CYb Cde Ck CD Cb f1 f2 f3 f4 f5 => h _ _ _ _ _ _ _ _ _ _ (h3 CYb Cde Ck CD Cb f1 f2 f3 f4 f5)⟩
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hT : RestTail) (hM : RestMatch) : RestCountLow := by
  unfold RestCountLow
  unfold RestTail at hT
  unfold RestMatch at hM
  refine transported_of_imp ?_ (transported_and (transported_and threshold_standard_one hT) hM)
  intro _ _ _ _ _ _ _ _ _ _ h
  exact countLow_of h.1.1 h.1.2 h.2
end Formalism.MainNotions.ColumnSystems.Pf
