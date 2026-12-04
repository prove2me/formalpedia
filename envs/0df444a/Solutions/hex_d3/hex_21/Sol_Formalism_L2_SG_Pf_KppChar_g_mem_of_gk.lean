-- Prove2me | solution 1 for Formalism.L2.SG.Pf.KppChar.g_mem_of_gk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:25:10.515631+00:00
-- url     : https://prove2.me/submissions/84b364a9-8ba1-4550-ad11-ac7aa05d0100

import Mathlib
import Definitions.hex_72.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppRedW
import Definitions.hex_bf.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKer
import Definitions.hex_2d.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppCharA
import Theorems.hex_ae.hex_2c.Thm_Formalism_L2_SG_Pf_KppChar_g_eq_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppChar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf Formalism.L2.SG.Pf.AllRowsRedKerA
  Formalism.L2.SG.Pf.AllRowsRedKer Formalism.L2.SG.Pf.KppRedW
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.KppChar
theorem _root_.solution {P : Ideal (𝓞 X.B.I.E)} {k : Fin 2} (h : ((D.host.g k : ℕ) : 𝓞 X.B.I.E) ∈ P) :
    ((X.B.g : ℕ) : 𝓞 X.B.I.E) ∈ P := by
  rw [g_eq_cast]
  fin_cases k
  · exact P.mul_mem_right _ h
  · exact P.mul_mem_left _ h
end Formalism.L2.SG.Pf.KppChar
