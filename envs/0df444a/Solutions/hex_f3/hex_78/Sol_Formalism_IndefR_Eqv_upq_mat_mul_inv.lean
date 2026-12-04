-- Prove2me | solution 1 for Formalism.IndefR.Eqv.upq_mat_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:47.597426+00:00
-- url     : https://prove2.me/submissions/49a4009e-0054-4d60-81cf-6e148ff78265

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Theorems.hex_8c.hex_4c.Thm_Formalism_IndefR_Eqv_upq_mat_mul
import Theorems.hex_31.hex_52.Thm_Formalism_IndefR_Eqv_upq_mat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Eqv
theorem _root_.solution {p q : ℕ} (a : UpqT p q) : UpqT.mat a * UpqT.mat a⁻¹ = 1 := by
  rw [← upq_mat_mul, mul_inv_cancel, upq_mat_one]
end Formalism.IndefR.Eqv
