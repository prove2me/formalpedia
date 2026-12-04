-- Prove2me | solution 1 for Formalism.L2.Col.til_tmv_int_of_iA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:39:18.545321+00:00
-- url     : https://prove2.me/submissions/31f4ae6f-2914-481b-962e-b6bbda581213

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_40.hex_e8.Def_Formalism_LocalToGlobal_Columns_TiedTilA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.Col
theorem _root_.solution {a : E} (h : iA F E a ∈ Formalism.L2.Herm.intAf F E) : ∃ r : 𝓞 E, algebraMap (𝓞 E) E r = a := by
  have h1 : (fun _ : Fin 1 => a) ∈ Formalism.UG.CS.globLat (F := F) (1 : GL (Fin 1) (E ⊗[F] Formalism.L2.Herm.Af F)) (stdLat E 1) := by
    rw [mem_globLat]
    intro i
    rw [pullV_one]
    exact h
  rw [globLat_one_std, mem_stdLat] at h1
  exact h1 0
end Formalism.L2.Col
