-- Prove2me | Theorems.hex_3b.hex_fc.Thm_GlobalTheory_DualEval_liftAt_isLocalHom
-- name    : GlobalTheory.DualEval.liftAt_isLocalHom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:25.925779+00:00
-- url     : https://prove2.me/theorems/3bfc6dce-ab66-4c1d-8cad-2810b22e6797
-- title:
--   Dual Eval: lift At is Local Hom
-- statement:
--   The Dual Eval construction uses the lift At is Local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L73-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvalRingPointDualNumberSndLinearDerivation.lean#L73-L87

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.DualEval
attribute [local instance] RingHom.ker_isPrime
variable {S K : Type} [CommRing S] [Field K] (ψ : S →+* K)

theorem GlobalTheory.DualEval.liftAt_isLocalHom (φ : S →+* DualNumber K) (hφ : ∀ s, (φ s).fst = ψ s) :
    IsLocalHom ((TrivSqZeroExt.fstHom K K K).toRingHom.comp (liftAt ψ φ hφ)) := by sorry
