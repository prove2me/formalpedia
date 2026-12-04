-- Prove2me | solution 1 for GlobalTheory.UPel.Sm.KSCount.finrank_map_add_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:28:36.901664+00:00
-- url     : https://prove2.me/submissions/a37808e7-db76-4c88-942c-1057312a1994

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMapEqOfKerEq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.KSCount
open Module GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
variable {k H O : Type*} [Field k] [AddCommGroup H] [Module k H] [Ring O]
namespace GlobalTheory.UPel.Sm.KSCount
theorem _root_.solution {M N : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup N] [Module k N] (p : Submodule k M) (f : M →ₗ[k] N) :
    finrank k (p.map f) + finrank k (LinearMap.ker (f ∘ₗ p.subtype)) = finrank k p := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ p.subtype), LinearMap.range_comp,
    Submodule.range_subtype]
end GlobalTheory.UPel.Sm.KSCount
