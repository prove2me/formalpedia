-- Prove2me | solution 1 for GlobalTheory.NL.FiniteRestrictionH1f.mem_H1f_iff_res_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:42:56.620258+00:00
-- url     : https://prove2.me/submissions/559e3237-ae2b-44f9-a9d6-4750cceec4cd

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryOfFiniteIndex
import Definitions.hex_3d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemH1fIffResMem
import Theorems.hex_94.hex_5b.Thm_GlobalTheory_NL_FiniteRestrictionH1f_GKs_finiteIndex
import Theorems.hex_25.hex_7e.Thm_GlobalTheory_NL_FiniteRestrictionH1f_mem_H1fT_iff_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FiniteRestrictionH1f
namespace GlobalTheory.NL.FiniteRestrictionH1f
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW),
    Pr2b D HW F := by
  intro D HW F l _ K s LL h T _ κ
  have hfin := GKs_finiteIndex (D.loc l) K LL _ ((HW l).W K s LL h)
  refine (mem_H1fT_iff_res ((D.loc l).PD K) T ((HW l).W K s LL h).GKs κ).trans ?_
  constructor
  · rintro ⟨c, hx, hc⟩
    exact ⟨c, ⟨c.2, c.2.1, hx⟩, hc⟩
  · rintro ⟨c, ⟨-, -, hx⟩, hc⟩
    exact ⟨c, hx, hc⟩
end GlobalTheory.NL.FiniteRestrictionH1f
