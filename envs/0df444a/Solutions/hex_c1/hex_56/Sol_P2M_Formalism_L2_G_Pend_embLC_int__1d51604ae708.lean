-- Prove2me | solution 1 for P2M_Formalism_L2_G_Pend_embLC_int__1d51604ae708
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:48.715981+00:00
-- url     : https://prove2.me/submissions/e8cf9ef7-c149-4494-9012-c687c4624b06

import Definitions.hex_e1.hex_6e.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionAlgebraCp
import Definitions.hex_4c.hex_00.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ConditionIffAdditiveMaps
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d1.hex_58.Thm_Formalism_L2_G_Pend_embLC_int
import Theorems.hex_d4.hex_06.Thm_Formalism_L2_G_Pend_norm_wToC_le
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
variable {n : ℕ} (L : IntermediateField (KO p n) (Om p n)) [FiniteDimensional (KO p n) L]
namespace Formalism.L2.G.Pend
theorem _root_.solution (x : OL p n L) : ‖embLC (k0ToC p) L (algebraMap (OL p n L) L x)‖ ≤ 1 :=
  embLC_int (k0ToC p) (fun y => by rw [witt_fraction_to_Cp_algebraMap]; exact norm_wToC_le p y) L x
end Formalism.L2.G.Pend
