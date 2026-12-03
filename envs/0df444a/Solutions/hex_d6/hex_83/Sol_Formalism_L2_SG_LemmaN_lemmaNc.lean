-- Prove2me | solution 1 for Formalism.L2.SG.LemmaN.lemmaNc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:22.149417+00:00
-- url     : https://prove2.me/submissions/92b08cb7-767e-4a17-b810-c1d2e6027ebd

import Mathlib
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_e2.hex_b5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_LemmaN
import Theorems.hex_bb.hex_66.Thm_Formalism_L2_SG_LemmaN_orderOf_dvd_of_isProP
import Theorems.hex_78.hex_51.Thm_Formalism_L2_SG_LemmaN_eq_one_of_dvd_two_primes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LemmaN
open NumberField IsDedekindDomain Ideal
namespace Formalism.L2.SG.LemmaN
theorem _root_.solution : LemmaNc := by
  intro Γ _ β hfin g₁ g₂ hg₁ hg₂ hne _ _ Q₁ _ _ hQ₁ Q₂ _ _ hQ₂ f₁ f₂ i₁ i₂
  have hf₁ : IsOfFinOrder (f₁ β) := by
    rw [← orderOf_pos_iff, orderOf_injective f₁ i₁ β]; exact hfin.orderOf_pos
  have hf₂ : IsOfFinOrder (f₂ β) := by
    rw [← orderOf_pos_iff, orderOf_injective f₂ i₂ β]; exact hfin.orderOf_pos
  obtain ⟨a, ha⟩ := orderOf_dvd_of_isProP hQ₁ hf₁
  obtain ⟨b, hb⟩ := orderOf_dvd_of_isProP hQ₂ hf₂
  rw [orderOf_injective f₁ i₁ β] at ha
  rw [orderOf_injective f₂ i₂ β] at hb
  exact eq_one_of_dvd_two_primes hg₁ hg₂ hne ha hb
end Formalism.L2.SG.LemmaN
