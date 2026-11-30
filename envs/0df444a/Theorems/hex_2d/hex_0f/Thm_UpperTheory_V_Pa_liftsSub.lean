-- Prove2me | Theorems.hex_2d.hex_0f.Thm_UpperTheory_V_Pa_liftsSub
-- name    : UpperTheory.V.Pa.liftsSub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:21:42.68413+00:00
-- url     : https://prove2.me/theorems/2d0f98a2-612a-5c0d-b1a1-6204490554bd
-- title:
--   Pa: lifts Sub
-- statement:
--   The Pa construction uses the lifts Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LiftsSub.lean#L124-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LiftsSub.lean#L124-L148

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_30.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_BndOps
import Definitions.hex_cb.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LiftsSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.liftsSub :
    ∀ (l : ℕ) [Fact l.Prime] (L : Loc) (G G0 : Glob l L) (h : G.Hom G0) (n : ℕ) (x : NP G0.frame n), ∀ (k : Kap x), Lifts h k 0 ∧ (∀ z z' : Fin k.g → G.G₀ → Matrix (Fin n) (Fin n) x.Fr, Lifts h k z → Lifts h k z' → Lifts h k (z + z')) ∧ ∀ (c : x.Fr) (z : Fin k.g → G.G₀ → Matrix (Fin n) (Fin n) x.Fr), Lifts h k z → Lifts h k (c • z) := by sorry
