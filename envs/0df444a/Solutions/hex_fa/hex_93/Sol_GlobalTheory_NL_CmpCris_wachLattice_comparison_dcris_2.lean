-- Prove2me | solution 2 for GlobalTheory.NL.CmpCris.wachLattice_comparison_dcris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:47:56.607203+00:00
-- url     : https://prove2.me/submissions/28a845d6-c4b4-4f15-b0e4-c45fe0df89cf

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_d5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmpIsoOfExpansions
import Definitions.hex_52.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeComparisonDcris
import Theorems.hex_2d.hex_e9.Thm_GlobalTheory_NL_CmpCris_cmp_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CmpCris
namespace GlobalTheory.NL.CmpCris
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) : P3 D HW F Cm := by
  intro l _ K s LL h T hT
  obtain ⟨h1, h2, -, h4⟩ := cmp_iso D HW F Cm l K s LL h T hT
  refine ⟨fun x hx => ?_, h2, fun x k hk => h4 x k hk⟩
  obtain ⟨y, rfl⟩ := (h1 x).1 hx
  exact ⟨y, y.2, rfl⟩
end GlobalTheory.NL.CmpCris
