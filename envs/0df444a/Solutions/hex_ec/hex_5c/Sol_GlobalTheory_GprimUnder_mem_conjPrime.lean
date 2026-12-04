-- Prove2me | solution 1 for GlobalTheory.GprimUnder.mem_conjPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:09:42.467377+00:00
-- url     : https://prove2.me/submissions/c7e88fb3-4d2c-448f-a7e1-79aa83eccde3

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_01.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTypePrimeUnderEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.GprimUnder
namespace GlobalTheory.GprimUnder
theorem _root_.solution (X : Fields) (P : HeightOneSpectrum (𝓞 X.E)) (a : 𝓞 X.E) :
    a ∈ (conjPrime X P).asIdeal ↔ X.conjO a ∈ P.asIdeal := Ideal.mem_comap
end GlobalTheory.GprimUnder
