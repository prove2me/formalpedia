-- Prove2me | solution 1 for Formalism.MainNotions.S.ArithAx.toF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:53:33.953414+00:00
-- url     : https://prove2.me/submissions/3a914d0d-5725-49ac-a6a8-2abbb08134c6

import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_63.hex_57.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsGramNorm
import Definitions.hex_4e.hex_24.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PSDKOnOfPSDK
import Theorems.hex_1b.hex_e3.Thm_Formalism_MainNotions_S_LocalFrameAxioms_PSDKOn_of_PSDK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory NumberField Filter Topology
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalFrameAxioms
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ComplexOrder
variable (D : D7)
variable {D}
namespace Formalism.MainNotions.S.LocalFrameAxioms
namespace _root_.Formalism.MainNotions.S.ArithAx
theorem _root_.solution {L : LatticeDataWithDual D} {Kd : KernelData D} (h : ArithAx D L Kd) : ArithAxF D L Kd := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨h0, h1, h2, h3, fun Sg => ⟨Kd.Th, fun j s hs hjs => ?_⟩⟩
  obtain ⟨a, b, c, d⟩ := h4 j s hs hjs
  exact ⟨fun t ht _ => PSDKOn_of_PSDK (a t ht) _, fun t l hl _ _ _ _ => by rw [b t l hl],
    fun t => PSDKOn_of_PSDK (c t) _, fun X hX => PSDKOn_of_PSDK (d X hX) _⟩
end _root_.Formalism.MainNotions.S.ArithAx
end Formalism.MainNotions.S.LocalFrameAxioms
