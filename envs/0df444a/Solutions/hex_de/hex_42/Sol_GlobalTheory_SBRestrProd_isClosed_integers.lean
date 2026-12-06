-- Prove2me | solution 1 for GlobalTheory.SBRestrProd.isClosed_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:08.132027+00:00
-- url     : https://prove2.me/submissions/835bbcac-46eb-4e7c-b9d3-c27300629445

import Mathlib
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_a7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatInvariantUnderIntegralLattice
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_29.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFunctionFactorizableSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.DblEval
noncomputable section
open GlobalTheory GlobalTheory.SBRestrProd
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SBRestrProd
theorem _root_.solution (v : Pl F) : IsClosed (v.adicCompletionIntegers F : Set (Fv F v)) :=
  GroundTheory.Global.isClosed_adicCompletionIntegers v
end GlobalTheory.SBRestrProd
