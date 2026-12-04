-- Prove2me | solution 1 for GlobalTheory.SphPar.exists_isUnifV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:23:13.082026+00:00
-- url     : https://prove2.me/submissions/392bbffd-0a4b-4c6b-b375-8006ed0b28e5

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_ed.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalCoefficientElementarySymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.SphPar
namespace GlobalTheory.SphPar
theorem _root_.solution (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) :
    ∃ ϖ : P.adicCompletion E, IsUnifV E P ϖ := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer E
  refine ⟨(π : P.adicCompletion E), ?_⟩
  unfold IsUnifV
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  rfl
end GlobalTheory.SphPar
