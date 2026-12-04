-- Prove2me | solution 1 for Formalism.IndefR.Eqv.isAddFD_FDM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:11:52.156399+00:00
-- url     : https://prove2.me/submissions/debdc05f-bfd9-4e4d-b4bf-289c041f7424

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Theorems.hex_7f.hex_fe.Thm_Formalism_IndefR_Eqv_exUM
import Theorems.hex_07.hex_a5.Thm_Formalism_IndefR_Eqv_meas_FDM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (m n : ℕ) (μ : Measure (Mx D m n)) : IsAddFundamentalDomain (ratMx D m n) (FDM D m n) μ :=
  IsAddFundamentalDomain.mk' (meas_FDM m n).nullMeasurableSet (exUM m n)
end Formalism.IndefR.Eqv
