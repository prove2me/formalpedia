-- Prove2me | solution 1 for Formalism.L2.DIV.mem_princAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:37:41.16745+00:00
-- url     : https://prove2.me/submissions/441b92cd-7ba5-4f29-85fb-c352ac299a00

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_7e.hex_41.Def_Formalism_SatakeDualWeyl_DefsCS
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution {β : GL (Fin n) (E ⊗[F] Af F)} {PP : Pl E} {x : GL (Fin n) (E ⊗[F] Af F)} :
    x ∈ princAt β PP ↔ x ∈ St β ∧ redFn β PP x = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    show ext1 (St β) (redAt β PP) y.1 = 1
    rw [extendOne_of_mem _ y.2]
    exact hy
  · rintro ⟨h1, h2⟩
    unfold redFn at h2
    rw [extendOne_of_mem _ h1] at h2
    exact ⟨⟨x, h1⟩, h2, rfl⟩
end Formalism.L2.DIV
