-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.universal_general_of_frame_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:41:35.979695+00:00
-- url     : https://prove2.me/submissions/57bc0bdf-1a1d-4f53-ab99-1362aebd430b

import Mathlib
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_5a.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_PsCoprimeOf
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_89.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondComparisonInCoordinates
import Definitions.hex_32.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeMembershipPolynomialGamma
import Theorems.hex_d0.hex_b8.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_univNN
import Theorems.hex_44.hex_8c.Thm_Formalism_MainNotions_UnusedSlot80_UnivC_univCore_of
import Theorems.hex_54.hex_58.Thm_Formalism_MainNotions_UnusedSlot80_KF_psStable_of
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial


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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80.KL Formalism.MainNotions.UnusedSlot80.UnivC
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hAdm : AdmUnivA D HW F Cm) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (_hH : Formalism.MainNotions.LiftingTheory.ConclusionH D HW F) (hFr : UnivFrameL D HW) (hSec : UnivSecL D HW)
    (hGen : UnivGenL D HW) (hLift : UnivLiftL D HW) : UniversalComponentCaseA D HW F Cm := by
  intro l _ K LL hG hA h5
  have hR := ring_condition_uniformizer_polynomial D HW F h9 l K LL hA
  have : FiniteDimensional ℚ_[l] ↥(K0 K) := ((D.loc l).PD K).finK₀
  have : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  refine ⟨univNN _, fun {_} => ?_⟩
  exact univCore_of _ _ (Formalism.MainNotions.WachCoordinates.Br.isUnit_π₀ hR) (KF.psStable_of _ hR) (hAdm.2.2.1 l K LL hA h5)
    (hFr l K LL hG hA h5) (hSec l K LL hG hA h5) (hGen l K LL hG hA h5) (hLift l K LL hG hA h5)
end Formalism.MainNotions.UnusedSlot80
