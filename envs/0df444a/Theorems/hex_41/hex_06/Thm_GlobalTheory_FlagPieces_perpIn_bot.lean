-- Prove2me | Theorems.hex_41.hex_06.Thm_GlobalTheory_FlagPieces_perpIn_bot
-- name    : GlobalTheory.FlagPieces.perpIn_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:21:11.801443+00:00
-- url     : https://prove2.me/theorems/4106e8fe-a074-55b2-9ac0-3ab4b36c8268
-- title:
--   Flag Pieces: perp In bot
-- statement:
--   The Flag Pieces construction uses the perp In bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmallSizeCanonicalFlagPiecesProperties.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SmallSizeCanonicalFlagPiecesProperties.lean#L25-L32

import Mathlib
import Definitions.hex_6f.hex_01.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsProjOnOne
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistableStatement
import Definitions.hex_a1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPointStatement
import Definitions.hex_21.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallSizeCanonicalFlagPiecesProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep Formalism.HN
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.FlagPieces

theorem GlobalTheory.FlagPieces.perpIn_bot (I : AutInst) (x : I.GA) : perpIn I x ⊥ = lamX I x := by sorry
