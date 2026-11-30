-- Prove2me | Theorems.hex_17.hex_31.Thm_GlobalTheory_Count_FrameMajorant_normAt_mul
-- name    : GlobalTheory.Count.FrameMajorant.normAt_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:35:32.216153+00:00
-- url     : https://prove2.me/theorems/173122bf-051d-5131-a90e-e2f47c38edba
-- title:
--   Frame Majorant: norm At mul
-- statement:
--   The Frame Majorant construction uses the norm At mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointMajorantFramesGiveMajorants.lean#L89-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutPointMajorantFramesGiveMajorants.lean#L89-L105

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.FrameMajorant
variable (I : AutInst)

theorem GlobalTheory.Count.FrameMajorant.normAt_mul (x : I.GA) (w : InfinitePlace I.E) (k : I.GA) (hk : ∀ v, uMat (k.1 v) ∈ Kset (I.ε v))
    (y : Fin I.n → I.E) :
    Formalism.HermitianLatticesTheory.normAt (bas I) (frm I (x * k)) w y = Formalism.HermitianLatticesTheory.normAt (bas I) (frm I x) w y := by sorry
