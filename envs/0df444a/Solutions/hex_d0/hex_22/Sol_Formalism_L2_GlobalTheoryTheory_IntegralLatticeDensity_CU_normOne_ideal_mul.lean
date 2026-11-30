-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU.normOne_ideal_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:32.330461+00:00
-- url     : https://prove2.me/submissions/7103ea19-e341-456d-b559-4fbddbfb8d6a

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Theorems.hex_9f.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_cS_mul
import Theorems.hex_08.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_normOne_ideal_iff_mul_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
theorem _root_.solution {𝔞 𝔟 : IdE D} (ha : N1 D 𝔞) (hb : N1 D 𝔟) : N1 D (𝔞 * 𝔟) := by
  rw [normOne_ideal_iff_mul_conj] at *
  rw [cS_mul, mul_mul_mul_comm, ha, hb, one_mul]
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CU
