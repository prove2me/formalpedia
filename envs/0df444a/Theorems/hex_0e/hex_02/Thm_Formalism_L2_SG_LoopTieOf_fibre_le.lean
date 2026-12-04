-- Prove2me | Theorems.hex_0e.hex_02.Thm_Formalism_L2_SG_LoopTieOf_fibre_le
-- name    : Formalism.L2.SG.LoopTieOf.fibre_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:41.918598+00:00
-- url     : https://prove2.me/theorems/0e02352b-e5f0-5501-aa14-8b687d960940
-- title:
--   Loop Tie Of: fibre le
-- statement:
--   The Loop Tie Of construction uses the fibre le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L83-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L83-L131

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}

theorem Formalism.L2.SG.LoopTieOf.fibre_le (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {u u' : D.what₂.Word} (p : D.s.Pair u u') (S : Finset (TT Y u u' × TT Y u u'))
    (hS : ∀ x ∈ S, ∃ h : rowL x.1 = rowL x.2, hI.eP u u' p = pairOf x h) :
    ∑ x ∈ S, ‖(Y.tO u u').vec x.1‖ * ‖(Y.tO u u').vec x.2‖ ≤ Formalism.MainNotions.BridgeLemma.wP T p := by sorry
