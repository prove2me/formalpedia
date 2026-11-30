-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:16:54.054802+00:00
-- url     : https://prove2.me/submissions/376b4319-f9a3-46af-a8a7-64232ad27c1c

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimBasic
open Polynomial
namespace GlobalTheory.EtC.PrimBasic
theorem _root_.solution (q : ℕ) [NeZero q] : IsPrimitiveRoot (μc q) q :=
  Complex.isPrimitiveRoot_exp q (NeZero.ne q)
end GlobalTheory.EtC.PrimBasic
