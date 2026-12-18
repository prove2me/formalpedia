-- Prove2me | Theorems.hex_06.hex_d0.Thm_GlobalTheory_T_plurisubharmonic_off_boundary
-- name    : GlobalTheory.T.plurisubharmonic_off_boundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:00:05.332351+00:00
-- url     : https://prove2.me/theorems/06d02946-c62d-5255-ac60-da17992fbde3
-- title:
--   T: plurisubharmonic off boundary
-- statement:
--   The T construction uses the plurisubharmonic off boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlurisubharmonicOffBoundaryStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlurisubharmonicOffBoundaryStatement.lean#L8-L9

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundary
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlurisubharmonicOffBoundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.plurisubharmonic_off_boundary : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c u, GlobalTheory.FlagPoly.Dom u → ∀ σ, PshOff ((T.M c).A σ) ((T.M c).Z σ) ((T.F c).th u σ + ReciprocityTheory.AnForm.M.LocPot.ofFun ((T.F c).ph u σ)) := by sorry
