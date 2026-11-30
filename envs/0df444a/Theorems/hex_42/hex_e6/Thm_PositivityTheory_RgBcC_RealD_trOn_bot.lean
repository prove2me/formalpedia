-- Prove2me | Theorems.hex_42.hex_e6.Thm_PositivityTheory_RgBcC_RealD_trOn_bot
-- name    : PositivityTheory.RgBcC.RealD.trOn_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:22.278694+00:00
-- url     : https://prove2.me/theorems/42e6967c-1b8b-5852-a167-ceba05439e08
-- title:
--   Real D: tr On bot
-- statement:
--   The Real D construction uses the tr On bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/IsCoreMod.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/IsCoreMod.lean#L136-L140

import Definitions.hex_56.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLoc
import Definitions.hex_ab.hex_6e.Def_Formalism_RealPlaceAnalysis_StatementA
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat G th)
open PositivityTheory.RgBcC.Real
open Formalism.REAL (GlRel)
variable {n : ℕ}

theorem PositivityTheory.RgBcC.RealD.trOn_bot {M : Type*} [AddCommGroup M] [Module ℂ M] (f : M →ₗ[ℂ] M) : trOn ⊥ f = 0 := by sorry
