-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.self_mem_locSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:36.893031+00:00
-- url     : https://prove2.me/submissions/3e14140a-bb66-471a-8b87-d87396c36a71

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {S : Finset (HeightOneSpectrum (𝓞 E))} {F₀ : GA E a → ℂ}
namespace GlobalTheory.JSW.MirSemi
theorem _root_.solution : F₀ ∈ locSpan S F₀ :=
  Submodule.mem_sInf.2 fun _ hV => hV.1
end GlobalTheory.JSW.MirSemi
