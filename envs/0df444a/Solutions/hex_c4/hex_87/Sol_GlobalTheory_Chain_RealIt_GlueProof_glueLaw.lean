-- Prove2me | solution 1 for GlobalTheory.Chain.RealIt.GlueProof.glueLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:55:20.78764+00:00
-- url     : https://prove2.me/submissions/3d71578d-e6b1-4037-b148-3a838c953680

import Mathlib
import Definitions.hex_71.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChosenSeries
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MonomialMemRangeGlue
import Definitions.hex_9c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GluingLawHolds
import Theorems.hex_f2.hex_d7.Thm_GlobalTheory_Chain_RealIt_GlueProof_glue_update
import Theorems.hex_9f.hex_47.Thm_GlobalTheory_Chain_RealIt_GlueProof_glue_eq
import Theorems.hex_34.hex_38.Thm_GlobalTheory_Chain_RealIt_GlueProof_fockS_ins
import Theorems.hex_94.hex_b0.Thm_GlobalTheory_Chain_RealIt_GlueProof_fockT_ins
import Theorems.hex_3a.hex_e1.Thm_GlobalTheory_Chain_RealIt_GlueProof_glue_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.Chain.RealIt.GlueProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {a b : ℕ}
namespace GlobalTheory.Chain.RealIt.GlueProof
theorem _root_.solution : ∀ (D : D7) (a b : ℕ), GlueLaw D a b := by
  intro D a b
  refine ⟨glue_span, fun τ ε ε' P => ⟨fun X => ?_, fun Y => ?_⟩⟩
  · rw [glue_update, glue_eq τ P, fockS_ins]
  · rw [glue_update, glue_eq τ P, fockT_ins]
end GlobalTheory.Chain.RealIt.GlueProof
