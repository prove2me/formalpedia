-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.asm_iota_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:34:57.390208+00:00
-- url     : https://prove2.me/submissions/2e28dc13-0c31-4eb1-96ef-e84ffa3b6193

import Definitions.hex_78.hex_20.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GlueExists
import Definitions.hex_17.hex_f2.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_AsmOfMemComplF
import Theorems.hex_c7.hex_33.Thm_Formalism_L2_GenusGluing_Gen_asm_iota_OE_mem
import Theorems.hex_7c.hex_87.Thm_Formalism_L2_GenusGluing_Gen_asm_mem_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution {n : ℕ} {y : Sp E n} (hy : y ∈ stdLat E n) (i : Fin n) : iA F E (y i) ∈ Formalism.L2.Herm.intAf F E := by
  obtain ⟨b, hb⟩ := (asm_mem_std y).1 hy i
  rw [← hb]
  exact asm_iota_OE_mem b
end Formalism.L2.GenusGluing.Gen
