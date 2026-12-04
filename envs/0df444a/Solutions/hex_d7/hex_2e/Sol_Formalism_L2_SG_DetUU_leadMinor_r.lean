-- Prove2me | solution 1 for Formalism.L2.SG.DetUU.leadMinor_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:48:17.245852+00:00
-- url     : https://prove2.me/submissions/dff86921-f775-4e0a-b696-5ff594a579e5

import Mathlib
import Definitions.hex_ad.hex_04.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopsTies
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DetUU
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
open Formalism.MainNotions.S
namespace Formalism.L2.SG.DetUU
theorem _root_.solution (B : Matrix (Fin (r + 1)) (Fin (r + 1)) E) :
    leadMinorE B r = (B.submatrix Fin.castSucc Fin.castSucc).det := by
  unfold leadMinorE
  rw [dif_pos (Nat.le_succ r)]
  rfl
end Formalism.L2.SG.DetUU
