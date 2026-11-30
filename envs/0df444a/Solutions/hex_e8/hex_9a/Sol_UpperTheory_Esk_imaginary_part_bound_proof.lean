-- Prove2me | solution 1 for UpperTheory.Esk.imaginary_part_bound_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:31:06.279948+00:00
-- url     : https://prove2.me/submissions/8c870773-dd90-48c7-8bef-520752c32346

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_f4.hex_07.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ImaginaryPartBoundProof
import Theorems.hex_71.hex_91.Thm_UpperTheory_Esk_ImaginaryPartBound_good_fin
import Theorems.hex_a3.hex_37.Thm_UpperTheory_Esk_ImaginaryPartBound_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
namespace UpperTheory.Esk
theorem _root_.solution : UpperTheory.Esk.B1b → UpperTheory.Esk.B1c → UpperTheory.Esk.E0d → UpperTheory.Esk.Mult → UpperTheory.Esk.F4 := by
  intro hB hC hE hM F I Gf _ _ _ D hD a
  obtain ⟨c0, hc0, hmink⟩ := hD.mink
  obtain ⟨S0, C, c, hc, hnorm⟩ := hD.normal c0 hc0
  obtain ⟨Cm, hCm⟩ := hD.mul a⁻¹
  refine ⟨Prod.fst '' {q | UpperTheory.Esk.ImaginaryPartBound.Good D C c Cm (UpperTheory.Esk.ImaginaryPartBound.W D S0) a q},
    UpperTheory.Esk.ImaginaryPartBound.good_fin D hB hC hE hM hD C c Cm hc S0 a, ?_⟩
  intro γ ω hell hs
  exact UpperTheory.Esk.ImaginaryPartBound.move D hE hD a c0 hmink S0 C c hnorm Cm hCm γ ω hell hs
end UpperTheory.Esk
