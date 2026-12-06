-- Prove2me | solution 2 for Formalism.L2.KerInert.FrLocB.intAt_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:47:09.520997+00:00
-- url     : https://prove2.me/submissions/408a39f3-9307-4b93-b4eb-8f989f232867

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_51.hex_16.Thm_Formalism_L2_KerInert_FrLocB_isInt_int
import Theorems.hex_c6.hex_c4.Thm_Formalism_L2_KerInert_FrLocB_intAt_of_int
import Theorems.hex_61.hex_05.Thm_Formalism_L2_KerInert_FrLocB_intAt_mul
import Theorems.hex_73.hex_50.Thm_Formalism_L2_KerInert_FrLocB_intAt_sum
import Theorems.hex_ed.hex_a3.Thm_Formalism_L2_KerInert_FrLocB_intAt_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] (p : ℕ)
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, IntAt p (M i j)) :
    IntAt p M.det := by
  rw [Matrix.det_apply]
  refine intAt_sum p _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  exact intAt_mul p (intAt_of_int p (isInt_int _)) (intAt_prod p _ _ fun i _ => h _ _)
end Formalism.L2.KerInert.FrLocB
