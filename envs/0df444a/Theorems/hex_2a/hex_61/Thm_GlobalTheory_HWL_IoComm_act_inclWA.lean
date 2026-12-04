-- Prove2me | Theorems.hex_2a.hex_61.Thm_GlobalTheory_HWL_IoComm_act_inclWA
-- name    : GlobalTheory.HWL.IoComm.act_inclWA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:32.938506+00:00
-- url     : https://prove2.me/theorems/2a61f801-1c6b-5b21-a277-aad2b1d0d857
-- title:
--   Io Comm: act incl WA
-- statement:
--   The Io Comm construction uses the act incl WA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionLayerIoCommutesFrobeniusGalois.lean#L58-L61

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionLayerIoCommutesFrobeniusGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoComm
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.HWL.IoComm.act_inclWA {P : LocPrime l} (AI : LocAinf l P) (g : GQ l) (w : Ainf l) :
    (AI.actWCbHom g).toAlgHom (inclWA l w) = inclWA l ((AI.actWHom g).toAlgHom w) := by sorry
