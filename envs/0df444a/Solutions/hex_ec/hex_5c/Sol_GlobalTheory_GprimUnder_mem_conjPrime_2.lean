-- Prove2me | solution 2 for GlobalTheory.GprimUnder.mem_conjPrime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:59:30.05209+00:00
-- url     : https://prove2.me/submissions/06618e54-f847-44c1-b29d-c3bd309c1f41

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
theorem solution (X : Fields) (P : HeightOneSpectrum (𝓞 X.E)) (a : 𝓞 X.E) :
    a ∈ (conjPrime X P).asIdeal ↔ X.conjO a ∈ P.asIdeal := by 
  exact Iff.rfl
