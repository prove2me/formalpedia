-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues.idealVal_vp_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:35.953935+00:00
-- url     : https://prove2.me/submissions/264eec3b-2e71-48f4-b924-10759ea75845

import Mathlib
import Definitions.hex_c9.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RelativeDifferentValues
import Theorems.hex_46.hex_e5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RelativeDifferentValues_multiplicity_span_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
namespace GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
theorem _root_.solution {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))
    {p : ℕ} (h : (p : 𝓞 E) ∈ P.asIdeal) : idealVal_vp p P (Ideal.span {(p : 𝓞 E)}) = 1 :=
  div_self (by exact_mod_cast (multiplicity_span_pos P h).ne')
end GlobalTheory.IndefiniteRowSideFullHecke.RelativeDifferentValues
