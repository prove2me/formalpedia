-- Prove2me | solution 1 for UpperTheory.V.Sd.S2.emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:36:40.794644+00:00
-- url     : https://prove2.me/submissions/54d0fc57-42de-405f-85f7-63b41f73c7b2

import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_57.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_Imports
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual UpperTheory.V.Base
namespace UpperTheory.V.Sd.S2
theorem _root_.solution (k F Ω : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Field Ω] [Algebra k F] [Algebra k Ω]
    [Algebra F Ω] [IsScalarTower k F Ω] [IsAlgClosure k Ω] : Topology.IsEmbedding (galEmb k F Ω) :=
  haveI : IsAlgClosure F Ω := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
  (galEmbTop k F Ω).1
end UpperTheory.V.Sd.S2
