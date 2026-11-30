-- Prove2me | solution 1 for Formalism.MainNotions.designExists_of_choices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:46:26.411563+00:00
-- url     : https://prove2.me/submissions/505fa6bb-d105-4989-b378-d1e7999271ad

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Theorems.hex_23.hex_98.Thm_Formalism_MainNotions_dGamSize_of_dvd
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_78.hex_d7.Thm_Formalism_MainNotions_FamP_large_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {𝒞 : FamClass} {C0 : ℝ} {cT : ℝ → ℝ → ℝ} (hEx : DesignChoices 𝒞 C0 cT)
    (hTu : Closed 𝒞 fun {eps} Fm _ => cT eps Fm.CYL ≤ Fm.CTu → TuSize Fm)
    (hProv : Closed 𝒞 fun Fm _ => ChosenProviso Fm C0)
    (hThin : Closed 𝒞 fun Fm _ => BoxesF Fm → QDRowsF Fm → (∃ C5 : ℝ, 0 < C5 ∧ ChosenQD Fm C5) →
      ∃ c6 : ℝ, 0 < c6 ∧ ChosenThin Fm c6) : DesignExists 𝒞 C0 := by
  obtain ⟨ε0, h0, hEx⟩ := hEx
  obtain ⟨ε1, h1, hA⟩ := hTu.and (hProv.and hThin)
  refine ⟨min ε0 ε1, lt_min h0 h1, fun e he hle K => ?_⟩
  obtain ⟨K', hK'⟩ := hA e he (hle.trans (min_le_right _ _))
  obtain ⟨Fm, CH, C5, Cb, hc, hCH, hL, h5, hb, a1, a2, a3, a4, a5, a6, a7, a8, a9, -⟩ :=
    hEx e he (hle.trans (min_le_left _ _)) (K.sup K')
  obtain ⟨hL1, hL2⟩ := (Fm.large_sup K K' CH).1 hL
  obtain ⟨b1, b2, b3⟩ := hK' Fm CH hc hL2
  obtain ⟨c6, h6, b3⟩ := b3 a6 a7 ⟨C5, h5, a4⟩
  exact ⟨Fm, CH, hc, hCH, hL1, ⟨C5, c6, Cb, h5, h6, hb, a1, a2, a3, a4, b3, b2, a5⟩, b1 a9, dGamSize_of_dvd Fm a8⟩
end Formalism.MainNotions
