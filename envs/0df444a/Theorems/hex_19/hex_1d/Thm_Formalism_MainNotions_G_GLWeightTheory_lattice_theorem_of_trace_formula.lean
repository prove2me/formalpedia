-- Prove2me | Theorems.hex_19.hex_1d.Thm_Formalism_MainNotions_G_GLWeightTheory_lattice_theorem_of_trace_formula
-- name    : Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_trace_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:37:54.254402+00:00
-- url     : https://prove2.me/theorems/191d4a01-e473-5df0-8c3b-7c1c2889c278
-- title:
--   GLWeight Theory: lattice theorem of trace formula
-- statement:
--   The GLWeight Theory construction uses the lattice theorem of trace formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LatticeTheoremOfTraceFormula.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LatticeTheoremOfTraceFormula.lean#L9-L10

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_64.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LatticeTheoremOfTraceFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.lattice_theorem_of_trace_formula (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorEllPBound) (hTh : IsotypicProjectorTraceFormula) : IsotypicProjectorTheoremField D := by sorry
