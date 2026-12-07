-- Prove2me | solution 2 for GlobalTheory.T.p8_of_cmpOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:25.458823+00:00
-- url     : https://prove2.me/submissions/a32b0c19-69b0-41dd-b8e3-34aced9f293c

import Mathlib
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionIntegralCocycleAllPlaces
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionIntegralCocycleAllPlacesStatement
import Theorems.hex_44.hex_a5.Thm_GlobalTheory_NL_NygaardFrobeniusPower_crystalline_extension_integral_cocycle_all_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), P8 D HW F := by
  first | exact @GlobalTheory.NL.NygaardFrobeniusPower.crystalline_extension_integral_cocycle_all_places | exact GlobalTheory.NL.NygaardFrobeniusPower.crystalline_extension_integral_cocycle_all_places | (intros; apply GlobalTheory.NL.NygaardFrobeniusPower.crystalline_extension_integral_cocycle_all_places <;> assumption)
end _root_.GlobalTheory.T
