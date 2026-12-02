-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifting_case_A_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:00:06.662286+00:00
-- url     : https://prove2.me/submissions/9cfbe686-c54c-4587-8c3d-ccb2a7c42bc9

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_ce.hex_68.Thm_Formalism_MainNotions_LiftingTheory_linj_map_inj
import Theorems.hex_b8.hex_67.Thm_Formalism_MainNotions_LiftingTheory_linj_map_zero
import Theorems.hex_23.hex_25.Thm_Formalism_MainNotions_LiftingTheory_lker_HKer_D
import Theorems.hex_58.hex_a4.Thm_Formalism_MainNotions_LiftingTheory_liftb_HOne_holds
import Theorems.hex_7c.hex_1c.Thm_Formalism_MainNotions_LiftingTheory_liftb_HExt_holds
import Theorems.hex_e8.hex_9b.Thm_Formalism_MainNotions_LiftingTheory_hstr_A
import Theorems.hex_51.hex_8f.Thm_P2M_Formalism_MainNotions_LiftingTheory_coreLiftA_of__0797c705a413
import Theorems.hex_03.hex_b4.Thm_Formalism_MainNotions_CrystallineLiftingBounds_resK_holds
import Theorems.hex_4f.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_gam_zl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a2 : adm2 D HW F) (a5 : adm5 D HW F) (a6 : adm6 D HW F) (a9 : adm9 D HW F)
    (a13 : adm13 D HW F) (a14 : adm14 D HW F) (a15 : adm15 D HW F) (a18 : adm18 D HW F) (a19 : adm19 D HW F)
    (a21 : Formalism.MainNotions.CrystallineLiftingBounds.adm21 D HW F) (a22 : Formalism.MainNotions.CrystallineLiftingBounds.adm22 D HW F) (a23 : Formalism.MainNotions.CrystallineLiftingBounds.adm23 D HW F)
    (hWA : WachKillsCaseA D HW F) : LiftTheoremCaseA D HW F := by
  intro l _ K s LL h
  obtain ⟨z, hz, hzv⟩ := gam_zl (P := D.loc l) (H := HW l) h
  exact coreLiftA_of' (ℓ := l) ((HW l).W K s LL h) ((D.loc l).PD_p K) z hz
    (by rw [(HW l).W_s]; exact hzv) (a2 l K s LL h) (a5 l K s LL h) (a6 l K s LL h)
    (a9 l K s LL h) (a13 l K s LL h) (a14 l K s LL h) (a15 l K s LL h) (a18 l K s LL h)
    (a19 l K s LL h)
    (fun h1 h2 => (a21 l K s LL h).2 (by rw [← (HW l).W_s K s LL h]; exact h1)
      (by rw [← (D.loc l).PD_p K]; exact h2))
    (Formalism.MainNotions.CrystallineLiftingBounds.resK_holds D HW F l K s LL h) (a23 l K LL) (hWA l K s LL h) (lker_HKer_D D HW F a22 l K s LL h)
    (fun T₀ T₁ T₂ ι π hses => ⟨linj_map_inj _ ((F l).E K s LL h).tie ι π hses,
      linj_map_zero _ ((F l).E K s LL h).tie ι π hses⟩) (hstr_A D HW F a9 l K s LL h)
    (liftb_HExt_holds D HW F l K s LL h) (liftb_HOne_holds D HW F l K s LL h)
end Formalism.MainNotions.LiftingTheory
