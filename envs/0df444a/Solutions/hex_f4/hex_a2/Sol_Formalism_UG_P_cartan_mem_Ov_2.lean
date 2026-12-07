-- Prove2me | solution 2 for Formalism.UG.P.cartan_mem_Ov
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:16:36.151055+00:00
-- url     : https://prove2.me/submissions/dbe7c684-58d9-4d01-9efb-75ca4402aa12

import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e7.hex_ea.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Cartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism Formalism.UG Formalism.UG.P
open IsDedekindDomain NumberField
theorem solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (x : v.adicCompletion F) : x ∈ Ov F v ↔ Valued.v x ≤ 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
