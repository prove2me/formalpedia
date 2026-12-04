-- Prove2me | Theorems.hex_10.hex_55.Thm_GlobalTheory_ThA_TorusJac_dT_mul
-- name    : GlobalTheory.ThA.TorusJac.dT_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:25:59.919691+00:00
-- url     : https://prove2.me/theorems/10554f4d-be62-5cc6-b113-ddc5d71a8943
-- title:
--   Torus Jac: d T mul
-- statement:
--   The Torus Jac construction uses the d T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LebesgueRootCoordinatesMapBesselTorusConj.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LebesgueRootCoordinatesMapBesselTorusConj.lean#L17-L22

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}

theorem GlobalTheory.ThA.TorusJac.dT_mul (α β : ℂ) (i : Fin (2 * r + k + 1)) : dT k r α i * dT k r β i = dT k r (α * β) i := by sorry
