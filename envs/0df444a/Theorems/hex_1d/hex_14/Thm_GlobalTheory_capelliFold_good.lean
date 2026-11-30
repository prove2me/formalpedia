-- Prove2me | Theorems.hex_1d.hex_14.Thm_GlobalTheory_capelliFold_good
-- name    : GlobalTheory.capelliFold_good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:32:10.746379+00:00
-- url     : https://prove2.me/theorems/1d143e3b-3eaa-5122-abf8-a2a71515910a
-- title:
--   Global Theory: capelli Fold good
-- statement:
--   The Global Theory construction uses the capelli Fold good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliFoldAddSmul.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliFoldAddSmul.lean#L9-L13

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_7a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliFoldAddSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory

theorem GlobalTheory.capelliFold_good {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : ℂ) :
    ∀ w : List (Bool × ℝ), Formalism.FourierDecayAlt.P.Qx2.Good k r 0 Set.univ
      (fun f : B.Mat k r → E => List.foldr (fun (a : Bool × ℝ) G => s • Q.CV k r (a.2 : ℂ) G) f w)
  := by sorry
