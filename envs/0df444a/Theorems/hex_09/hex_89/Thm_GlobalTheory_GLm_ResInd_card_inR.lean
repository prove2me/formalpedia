-- Prove2me | Theorems.hex_09.hex_89.Thm_GlobalTheory_GLm_ResInd_card_inR
-- name    : GlobalTheory.GLm.ResInd.card_inR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T22:20:53.288343+00:00
-- url     : https://prove2.me/theorems/09898e9d-86a9-5196-ada3-f79a443c4375
-- title:
--   Res Ind: card in R
-- statement:
--   The Res Ind construction uses the card in R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L191-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionBlockDiagEqHarishChandraGelfan.lean#L191-L213

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.ResInd.card_inR (i n : ℕ) (hi : i ≤ n) :
    ((Finset.univ.filter fun p : Gn g n => InR i (p : Mt g n)).card : ℂ) =
      (g : ℂ) ^ (i * (n - i)) * Fintype.card (Gn g i) *
        (Finset.univ.filter fun u : Gn g (n - i) => IsUniUp (u : Mt g (n - i))).card := by sorry
