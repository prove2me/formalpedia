-- Prove2me | solution 1 for GlobalTheory.CongNIndex.one_tmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:01.139643+00:00
-- url     : https://prove2.me/submissions/c1966945-ba7f-4492-b8c0-825e60606517

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_83.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitsFiniteCosets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongNIndex
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CongNIndex
theorem _root_.solution {a : FiniteAdeleRing (𝓞 F) F} (ha : a ∈ intAd F) :
    (1 : E) ⊗ₜ[F] a ∈ RInt F E :=
  Subring.subset_closure (Set.mem_union_right _ ⟨⟨a, ha⟩, rfl⟩)
end GlobalTheory.CongNIndex
