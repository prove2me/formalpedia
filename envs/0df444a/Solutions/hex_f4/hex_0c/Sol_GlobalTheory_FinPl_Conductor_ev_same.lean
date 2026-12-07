-- Prove2me | solution 1 for GlobalTheory.FinPl.Conductor.ev_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:07:48.558765+00:00
-- url     : https://prove2.me/submissions/9537eca1-9941-4cb9-a02b-440f68722740

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer NumberField Filter
open IsDedekindDomain
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Conductor
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
namespace GlobalTheory.FinPl.Conductor
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) : evalV F v (singleV F v 1) = 1 :=
  GlobalTheory.LatVac.evalV_singleV_same F v
end GlobalTheory.FinPl.Conductor
