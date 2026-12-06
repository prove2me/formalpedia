-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LFixW.trA_plc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:06:58.436172+00:00
-- url     : https://prove2.me/submissions/ef13fb9a-b581-4766-9de3-e5e0f359cc00

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
import Theorems.hex_09.hex_83.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compFin_plc_self
import Theorems.hex_85.hex_d2.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compFin_plc_ne
import Theorems.hex_31.hex_8e.Thm_PositivityTheory_Rg_Rsw_L_LFixW_compInf_plc
import Theorems.hex_29.hex_8c.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trA_fst
import Theorems.hex_a1.hex_53.Thm_PositivityTheory_Rg_Rsw_L_LFixW_trA_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LFixW
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.StdUnn
variable {D : D7}
namespace PositivityTheory.Rg.Rsw.L.LFixW
theorem _root_.solution (v : Pl D) (t : Fv D.host.F v ⊗[D.host.F] D.host.E) :
    trA (plc D.host.E v t) =
      pairA D.host.F 0 (singleV D.host.F v (Algebra.trace (Fv D.host.F v) (Fv D.host.F v ⊗[D.host.F] D.host.E) t)) := by
  refine Prod.ext (funext fun w => ?_) (Subtype.ext (funext fun w => ?_))
  · rw [trA_fst, compInf_plc, map_zero]; rfl
  · show (trA (plc D.host.E v t)).2 w = (singleV D.host.F v _) w
    rw [trA_snd]
    by_cases h : w = v
    · subst h; rw [compFin_plc_self, sgl_self]
    · rw [compFin_plc_ne h, map_zero, sgl_ne v _ h]
end PositivityTheory.Rg.Rsw.L.LFixW
