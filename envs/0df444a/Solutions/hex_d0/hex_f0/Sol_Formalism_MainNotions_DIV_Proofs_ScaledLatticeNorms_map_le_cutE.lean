-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.map_le_cutE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:32:18.106199+00:00
-- url     : https://prove2.me/submissions/0de77c83-822f-45ed-ab60-49299cd6ec8d

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]
namespace Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
theorem _root_.solution (A RP : HLat K) (e : Module.End K A.V) (j : RP.V →ₗ[K] A.V)
    (hrange : LinearMap.range j = LinearMap.range e) (hjL : ∀ x ∈ RP.L, j x ∈ A.L) :
    RP.L.map (j.restrictScalars (𝓞 K)) ≤ cutE A e A.L := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨hjL x hx, ?_⟩
  show j x ∈ LinearMap.range e
  rw [← hrange]; exact LinearMap.mem_range_self j x
end Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms
