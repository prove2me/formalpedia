-- Prove2me | Theorems.hex_1d.hex_f5.Thm_Formalism_IndefR_Tow_SobPf_Avg_pds_eq_iteratedFDeriv
-- name    : Formalism.IndefR.Tow.SobPf.Avg.pds_eq_iteratedFDeriv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:31:39.47878+00:00
-- url     : https://prove2.me/theorems/1df514fb-2a08-584b-8e58-5b487ac91bc8
-- title:
--   Avg: pds eq iterated FDeriv
-- statement:
--   The Avg construction uses the pds eq iterated FDeriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/PdsEqIteratedFDeriv.lean#L15-L27

import Definitions.hex_f2.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_IsUnitDetOfCartan
import Definitions.hex_6d.hex_b9.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_PdsEqIteratedFDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf Formalism.IndefR.Tow.SobPf.Avg
variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Formalism.IndefR.Tow.SobPf.Avg.pds_eq_iteratedFDeriv (L : List (Fin N)) {f : (Fin N → ℝ) → E} (hf : ContDiff ℝ ∞ f) (r : Fin N → ℝ) :
    OrbStPf.pds L f r = iteratedFDeriv ℝ L.length f r (fun i => Pi.single (L.get i) 1) := by sorry
