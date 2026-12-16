-- Prove2me | Theorems.hex_1f.hex_24.Thm_GlobalTheory_LocM_StepFrame_head_le_head
-- name    : GlobalTheory.LocM.StepFrame.head_le_head
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:01:05.481487+00:00
-- url     : https://prove2.me/theorems/1f245c15-3245-5d2d-8bfa-2b8a87dbd267
-- title:
--   Step Frame: head le head
-- statement:
--   The Step Frame construction uses the head le head property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDROfAllStepsHold.lean#L58-L68

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_b0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFramesStatement
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDROfAllStepsHold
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

theorem GlobalTheory.LocM.StepFrame.head_le_head {μ n r : ℕ} {u : Fin μ → N} {v : Fin n → N} (hu : LinearIndependent k u) (hr : r ≤ μ)
    (h : (head r u : Submodule k N) ≤ head r v) : r ≤ n ∧ (head r v : Submodule k N) ≤ head r u := by sorry
