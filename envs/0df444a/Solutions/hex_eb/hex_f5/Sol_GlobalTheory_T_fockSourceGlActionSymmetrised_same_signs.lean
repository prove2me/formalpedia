-- Prove2me | solution 1 for GlobalTheory.T.fockSourceGlActionSymmetrised_same_signs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:13:54.643742+00:00
-- url     : https://prove2.me/submissions/2126c5f8-c5b6-4ea5-9891-54c682a7ed3c

import Mathlib
import Definitions.hex_fb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSourceGlActionSymmetrisedSameSigns
import Mathlib
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_f2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColDerApply
import Definitions.hex_eb.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSourceGlActionSymmetrisedSameSignsStatement
import Theorems.hex_a2.hex_43.Thm_GlobalTheory_ColLie_fockS_eq_colDer_of_same_signs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ {D : D7} {a b : ℕ} (τ : D.what₂.Tau) (ε : Fin a → Bool) (ε' : Fin b → Bool) (Y : Matrix (Fin a) (Fin a) ℂ),
    (∀ i j, ε' i = ε j) →
    GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.fockS τ ε ε' Y = (GlobalTheory.ColLie.colDer τ Y : Module.End ℂ (PolF D b a)) + (((b : ℂ) / 2) * Y.trace) • 1 := by
  first | exact @GlobalTheory.ColLie.fockS_eq_colDer_of_same_signs | exact GlobalTheory.ColLie.fockS_eq_colDer_of_same_signs | (intros; apply GlobalTheory.ColLie.fockS_eq_colDer_of_same_signs <;> assumption)
