-- Prove2me | solution 1 for GlobalTheory.LKTorus.conjId_mem_intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:09:40.924618+00:00
-- url     : https://prove2.me/submissions/f18c4418-2c1c-4fa0-9404-0769c3c85a54

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_89.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdFMapAlgebraMap
import Theorems.hex_6b.hex_cf.Thm_GlobalTheory_LKTorus_sigR_mem_RInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open GlobalTheory GlobalTheory.LKTorus
variable (L : Type) [Field L] [NumberField L]
namespace GlobalTheory.LKTorus
theorem _root_.solution (c : L →ₐ[ℚ] L) {k : (AfE ℚ L)ˣ} (hk : k ∈ intU ℚ L) : conjId c k ∈ intU ℚ L := by
  rw [intU, Submonoid.mem_units_iff] at hk ⊢
  refine ⟨sigR_mem_RInt L c hk.1, ?_⟩
  rw [← map_inv]
  exact sigR_mem_RInt L c hk.2
end GlobalTheory.LKTorus
