-- Prove2me | solution 1 for GlobalTheory.HeckeP.inclK_mem_intKQ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:15:44.897166+00:00
-- url     : https://prove2.me/submissions/b728ddb8-c1a8-4bc4-a5a5-b2184c69d955

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_1a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableConjRangeGLSubringStatement
import Definitions.hex_58.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicIntegersQuotPrimePowOfFiniteDimStatement
import Definitions.hex_9d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePadicTensorUnramifiedIntegersQuotPrimePowStatement
import Definitions.hex_b9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPadicPowMulMemTensorUnramifiedIntegersStatement
import Definitions.hex_7d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommensurableMapConjProdPiStatement
import Definitions.hex_b5.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFr
import Theorems.hex_f0.hex_c3.Thm_GlobalTheory_LKRes_Model_mulMap_intKQ
import Theorems.hex_71.hex_c8.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_mem_Obar_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.HeckeP
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.HeckeP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ) (a : K) :
    inclK p K r a ∈ intKQ p K r ↔ a ∈ GlobalTheory.LKLoc.intK p K := by
  constructor
  · intro h
    have h1 := GlobalTheory.LKRes.Model.mulMap_intKQ p K r _ h
    have h2 : GlobalTheory.LKRes.Model.mulMap p K r (inclK p K r a) = (a : PadicAlgCl p) := by
      show (a : PadicAlgCl p) * 1 = _
      rw [mul_one]
    rw [h2] at h1
    exact (ReciprocityTheory.DiscreteGroups.LocalClassField.mem_Obar_iff (p := p)).2 h1
  · intro h
    exact Subring.subset_closure (Or.inl ⟨⟨a, h⟩, rfl⟩)
end GlobalTheory.HeckeP
