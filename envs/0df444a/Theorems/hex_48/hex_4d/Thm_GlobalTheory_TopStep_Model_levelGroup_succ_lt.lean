-- Prove2me | Theorems.hex_48.hex_4d.Thm_GlobalTheory_TopStep_Model_levelGroup_succ_lt
-- name    : GlobalTheory.TopStep.Model.levelGroup_succ_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:45:08.10448+00:00
-- url     : https://prove2.me/theorems/484da0d7-8aa2-51cd-a759-bf8bede967dd
-- title:
--   Model: level Group succ lt
-- statement:
--   The Model construction uses the level Group succ lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean#L300-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean#L300-L309

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {n N : ℕ} (hN : N = n + 1) {P : HeightOneSpectrum (𝓞 E)}
  (l : Lev (𝓞 E ⧸ P.asIdeal) K n)

theorem GlobalTheory.TopStep.Model.levelGroup_succ_lt {c : ℕ} (hc : 0 < c) : K1 hN l (c + 1) < K1 hN l c := by sorry
