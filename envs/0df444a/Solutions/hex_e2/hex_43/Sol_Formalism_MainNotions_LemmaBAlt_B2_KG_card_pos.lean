-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.KG_card_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:17:58.555012+00:00
-- url     : https://prove2.me/submissions/c7234b79-4429-4de1-8f0d-beae052801bd

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_91.hex_6b.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_rise_pos
import Theorems.hex_77.hex_5d.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_fall_pos
import Theorems.hex_79.hex_8a.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_eq
import Theorems.hex_e3.hex_b6.Thm_Formalism_MainNotions_LemmaBAlt_B2_wedgeR_ne
import Theorems.hex_2f.hex_60.Thm_Formalism_MainNotions_LemmaBAlt_B2_contrR_ne
import Theorems.hex_bb.hex_1d.Thm_Formalism_MainNotions_LemmaBAlt_B2_extOne_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {n : ℕ} {P : Type*} [CommRing P] {c : ℤ} {hs : ℕ → ℕ} {x : ℕ → Fin n → P} {j : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution (hc : 1 ≤ c) (x : ℕ → Fin n → P) (h0 : hs 0 = 0)
    (hst : ∀ j, hs (j + 1) ≤ hs j + 1 ∧ hs j ≤ hs (j + 1) + 1) :
    ∀ (j : ℕ) (J : Finset (Fin n)), KG c hs x j J ≠ 0 → J.card = hs j
  | 0, J, h => by rw [extOne_ne h, h0]; rfl
  | j + 1, J, h => by
    have ih := solution hc x h0 hst j
    have hj := hst j
    rcases lt_trichotomy (hs j) (hs (j + 1)) with h1 | h1 | h1
    · rw [KG_rise_pos hc h1] at h
      obtain ⟨m, hm, hK⟩ := wedgeR_ne h
      have h2 := ih _ hK
      rw [Finset.card_erase_of_mem hm] at h2
      have h3 := Finset.card_pos.mpr ⟨m, hm⟩
      omega
    · rw [KG_eq h1] at h
      rw [ih _ h, h1]
    · rw [KG_fall_pos hc h1] at h
      obtain ⟨m, hm, hK⟩ := contrR_ne h
      have h2 := ih _ hK
      rw [Finset.card_insert_of_notMem hm] at h2
      omega
end Formalism.MainNotions.LemmaBAlt.B2
