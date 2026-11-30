-- Prove2me | Theorems.hex_23.hex_6a.Thm_GlobalTheory_PosTrace_inner_pi
-- name    : GlobalTheory.PosTrace.inner_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:17:11.762334+00:00
-- url     : https://prove2.me/theorems/236a54bf-84a0-5229-8086-7e3b12e8f454
-- title:
--   Pos Trace: inner pi
-- statement:
--   The Pos Trace construction uses the inner pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfPositiveCoeffOrthogonalEmbeddings.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfPositiveCoeffOrthogonalEmbeddings.lean#L67-L68

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_30.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfPositiveCoeffOrthogonalEmbeddings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.PosTrace

theorem GlobalTheory.PosTrace.inner_pi {p q : ℕ} {T : GrpData p q} (π : URep T) (g : T.G) (a b : π.H) :
    inner ℂ (π.π g a) (π.π g b) = inner ℂ a b := by sorry
