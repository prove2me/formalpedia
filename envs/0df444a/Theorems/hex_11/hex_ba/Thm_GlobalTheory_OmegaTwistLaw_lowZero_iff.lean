-- Prove2me | Theorems.hex_11.hex_ba.Thm_GlobalTheory_OmegaTwistLaw_lowZero_iff
-- name    : GlobalTheory.OmegaTwistLaw.lowZero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:31.304678+00:00
-- url     : https://prove2.me/theorems/11badf1e-905e-522d-bd29-b782ae8cb18d
-- title:
--   Omega Twist Law: low Zero iff
-- statement:
--   The Omega Twist Law construction uses the low Zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistPlacesLocalDatumBlockTriangularLaw.lean#L93-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistPlacesLocalDatumBlockTriangularLaw.lean#L93-L106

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

theorem GlobalTheory.OmegaTwistLaw.lowZero_iff {a b r : ℕ} {gS : GL (Fin a) κ} {gT : GL (Fin b) κ}
    (hS : gS ∈ blockTri (blk2 r)) (hT : gT ∈ blockTri (blk2 r)) (y : Matrix (Fin b) (Fin a) κ) :
    LowZero r ((gT⁻¹).val * y * gS.val) ↔ LowZero r y := by sorry
