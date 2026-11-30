-- Prove2me | solution 1 for QEC.Semantics.detectableOn_iff_projectorEquation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T12:15:08.731132+00:00
-- url     : https://prove2.me/submissions/b5cc445a-316b-4aa1-a68c-c141c5bf5145

import Definitions.hex_f9.hex_60.Def_QEC_Semantics_ErrorCorrection_CodeSupport
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Theorems.hex_bf.hex_c7.Thm_QEC_Semantics_projectorEquation_of_detectableOnWithScalar
import Theorems.hex_e3.hex_1e.Thm_QEC_Semantics_detectableOnWithScalar_of_projectorEquation

set_option autoImplicit false
universe u
open QEC
open QEC.Semantics
noncomputable section
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteQuantumSystem H]
namespace QEC.Semantics
theorem _root_.solution
    (C : QuantumCode H) (E : Operator H) :
    DetectableOn C E ↔
      ∃ c : Complex, (C.projector.comp E).comp C.projector = c • C.projector := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, projectorEquation_of_detectableOnWithScalar hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, detectableOnWithScalar_of_projectorEquation hc⟩
end QEC.Semantics
