-- Prove2me | solution 1 for GlobalTheory.SeamSelfDual.mem_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:29:13.668158+00:00
-- url     : https://prove2.me/submissions/5c18130b-6e7d-4519-89ce-c8e5d47b4f73

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMemSpanField
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDual
import Theorems.hex_02.hex_11.Thm_GlobalTheory_SeamSelfDual_mem_range_iff
import Theorems.hex_ca.hex_ce.Thm_GlobalTheory_StandardLatticeSpan_mem_range_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SeamSelfDual
namespace GlobalTheory.SeamSelfDual
theorem _root_.solution {E : Type} [Field E] (x : E) :
    x ∈ (1 : Submodule (𝓞 E) E) ↔ IsIntegral ℤ x := by
  rw [Submodule.mem_one, ← mem_range_iff]
  rfl
end GlobalTheory.SeamSelfDual
