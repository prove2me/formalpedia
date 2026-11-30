-- Prove2me | solution 1 for Formalism.L2.SG.PtCell.upU_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:17:28.149185+00:00
-- url     : https://prove2.me/submissions/3be25651-b399-4dbd-b258-00280d957cf5

import Theorems.hex_67.hex_4b.Thm_P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e
import Mathlib
import Definitions.hex_1d.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_Point
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_f4.hex_7e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UpUMul
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PtCell
open Matrix
variable {K : Type*} [Field K] {N : ℕ}
namespace Formalism.L2.SG.PtCell
theorem _root_.solution {A B : Matrix (Fin N) (Fin N) K} (hA : UpU A) (hB : UpU B) : UpU (A * B) := by
  first | exact _root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e .. | (apply _root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e <;> assumption) | (intros; apply _root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e <;> assumption) | (intros; apply @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e <;> assumption) | (apply @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e <;> first | assumption | infer_instance) | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K ‹_› N A B hA hB | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K ‹_› N A B hA | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K ‹_› N A B | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K ‹_› N A | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K ‹_› N | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K ‹_› | exact @_root_.P2M_UpperTheory_Reformulated_B_Qh21_upU_mul__b87a6771494e K
end Formalism.L2.SG.PtCell
