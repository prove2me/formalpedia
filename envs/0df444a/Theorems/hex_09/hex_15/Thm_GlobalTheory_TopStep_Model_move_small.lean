-- Prove2me | Theorems.hex_09.hex_15.Thm_GlobalTheory_TopStep_Model_move_small
-- name    : GlobalTheory.TopStep.Model.move_small
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:34:25.732303+00:00
-- url     : https://prove2.me/theorems/0915f2da-6a73-55f8-a8ec-3c5aec2fcaad
-- title:
--   Model: move small
-- statement:
--   The Model construction uses the move small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean#L77-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean#L77-L93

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
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ}

theorem GlobalTheory.TopStep.Model.move_small {P : HeightOneSpectrum (𝓞 X.E)} {M e : ℕ} {κ : GLint X.E (R.N R.m) P} (hκ : κ ∈ prinCong _ P (2 * M + e))
    {y : HomE X.E (R.N (m2 + 1)) (R.N R.m)} (hy : SuppQ P M y) (s l) :
    ∃ z, IntAt P z ∧ κ.1 (y (Pi.single s 1)) l = y (Pi.single s 1) l + (qOf P : X.E) ^ (M + e) * z := by sorry
