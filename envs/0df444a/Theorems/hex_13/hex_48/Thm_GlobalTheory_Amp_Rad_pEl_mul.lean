-- Prove2me | Theorems.hex_13.hex_48.Thm_GlobalTheory_Amp_Rad_pEl_mul
-- name    : GlobalTheory.Amp.Rad.pEl_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:01:32.122905+00:00
-- url     : https://prove2.me/theorems/1348ee91-825e-436b-8924-d18ac219d980
-- title:
--   Rad: p El mul
-- statement:
--   The Rad construction uses the p El mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L193-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicStabilizerRadicalStructure.lean#L193-L206

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Rad
variable {k r : ℕ}

theorem GlobalTheory.Amp.Rad.pEl_mul (B B' : Fin r → Fin (k + 1) → ℂ) (S S' : Matrix (Fin r) (Fin r) ℂ) :
    pEl k r B S * pEl k r B' S' = pEl k r (B + B')
      (S + S' + Matrix.of fun a b => (herm (Hb k) (B b) (B' a) - herm (Hb k) (B' b) (B a)) / 2) := by sorry
