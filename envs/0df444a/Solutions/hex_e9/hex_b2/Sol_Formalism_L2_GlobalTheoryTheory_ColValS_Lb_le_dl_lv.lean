-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.ColValS.Lb_le_dl_lv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:36.674511+00:00
-- url     : https://prove2.me/submissions/a9e1f177-1b20-413e-97fc-6082bee91d84

import Definitions.hex_93.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_ColValS
import Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_e3.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_ClassesLevelZeroNonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.ColValS
theorem _root_.solution {D : D7} (Lv : LevelData D) (u : D.what₂.Word) :
    (Lv u).Lb ≤ dl D.sp.cm.sig (K0 D).J (Lv u).Lb := by
  intro x hx
  exact Submodule.subset_span ((Lv u).Lb_int x hx)
end Formalism.L2.GlobalTheoryTheory.ColValS
