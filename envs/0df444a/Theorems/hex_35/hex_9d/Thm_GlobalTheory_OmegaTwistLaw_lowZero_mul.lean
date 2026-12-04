-- Prove2me | Theorems.hex_35.hex_9d.Thm_GlobalTheory_OmegaTwistLaw_lowZero_mul
-- name    : GlobalTheory.OmegaTwistLaw.lowZero_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:25.549788+00:00
-- url     : https://prove2.me/theorems/359d6598-be25-51d3-b8fc-8378ebba1bed
-- title:
--   Omega Twist Law: low Zero mul
-- statement:
--   The Omega Twist Law construction uses the low Zero mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistPlacesLocalDatumBlockTriangularLaw.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistPlacesLocalDatumBlockTriangularLaw.lean#L14-L21

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlacesLocalDatumBlockTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OmegaTwistLaw
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.OmegaTwistLaw.lowZero_mul {a b c r : ℕ} {A : Matrix (Fin b) (Fin c) κ} {B : Matrix (Fin c) (Fin a) κ}
    (hA : LowZero r A) (hB : LowZero r B) : LowZero r (A * B) := by sorry
