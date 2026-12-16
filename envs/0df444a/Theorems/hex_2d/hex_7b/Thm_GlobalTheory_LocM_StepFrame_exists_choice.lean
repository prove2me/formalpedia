-- Prove2me | Theorems.hex_2d.hex_7b.Thm_GlobalTheory_LocM_StepFrame_exists_choice
-- name    : GlobalTheory.LocM.StepFrame.exists_choice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:46:58.51684+00:00
-- url     : https://prove2.me/theorems/2d7ba973-2a37-5767-8ad2-48e6e1af280b
-- title:
--   Step Frame: exists choice
-- statement:
--   The Step Frame construction uses the exists choice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L39-L56

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
import Theorems.hex_75.hex_66.Thm_GlobalTheory_SymLiftFrame_exists_choice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.LocM.MapComp GlobalTheory.LieLocBasis GlobalTheory.ShFam.EigLoc
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepFrame
variable {k N : Type} [Field k] [AddCommGroup N] [Module k N]

theorem GlobalTheory.LocM.StepFrame.exists_choice : ∀ (m : ℕ) (c : ∀ i : Fin m, Fin (i + 1) → N), (∀ i, LinearIndependent k (c i)) →
    ∃ s : ∀ i : Fin m, Fin (i + 1), LinearIndependent k fun i => c i (s i)
  := by sorry
