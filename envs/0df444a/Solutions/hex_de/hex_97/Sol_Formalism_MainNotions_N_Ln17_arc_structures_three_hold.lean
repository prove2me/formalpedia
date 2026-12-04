-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.arc_structures_three_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:37.17577+00:00
-- url     : https://prove2.me/submissions/f3551234-84b1-45cc-975d-586608e63263

import Mathlib
import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_42.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FinrankEqOneOfBijectiveBis
import Definitions.hex_ba.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulPowDifferenceIdentity
import Definitions.hex_5f.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LetterWindowBoundedBelow
import Definitions.hex_65.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcStructuresThreeHold
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_6d.hex_72.Thm_Formalism_MainNotions_N_Ln17_arc_filtration_low
import Theorems.hex_cb.hex_d7.Thm_Formalism_MainNotions_N_Ln17_arc_section_map
import Theorems.hex_b8.hex_ab.Thm_Formalism_MainNotions_N_Ln17_horizontal_frame_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Module
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {CR CA CB CK : ℝ} (hU : AdmBoundsB D HW F Cm CR CA CB CK)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) (hK : CaseA K LL) :
    Formalism.MainNotions.N.FrobeniusPowerSeries.ArcSecMapCore ((HW l).W K 1 LL hG) ∧
      Formalism.MainNotions.N.FrobeniusPowerSeries.HorFrameCore ((HW l).W K 1 LL hG) ∧ Formalism.MainNotions.N.FrobeniusPowerSeries.ArcFilLowCore ((HW l).W K 1 LL hG) := by
  have hpl : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have hFD : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hH := hU.a2.2.2.2.2.2.1 l K 1 LL hG
  have hTr := hU.a2.2.2.2.2.2.2.1 l K 1 LL hG
  have hP9 := hU.p9 l K 1 LL hG
  refine ⟨arc_section_map _ Subtype.val_injective
    (fun x hx => ⟨⟨x, ((D.loc l).v_O LL x).1 hx⟩, rfl⟩) hP9 hH hTr
    (fun hp5 => (hU.a12 l K LL hG hK (hpl ▸ hp5)).1), horizontal_frame_structure _ hH hP9, arc_filtration_low _⟩
end Formalism.MainNotions.N.Ln17
