-- Prove2me | Theorems.hex_1f.hex_58.Thm_Formalism_L2_SG_LoopTieOf_finSum_le
-- name    : Formalism.L2.SG.LoopTieOf.finSum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:34:19.428052+00:00
-- url     : https://prove2.me/theorems/1f5884d9-de1a-55dc-87df-2ee9e52c8ce6
-- title:
--   Loop Tie Of: fin Sum le
-- statement:
--   The Loop Tie Of construction uses the fin Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L140-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L140-L157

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

theorem Formalism.L2.SG.LoopTieOf.finSum_le (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {u u' : D.what₂.Word} (S : Finset (TT Y u u' × TT Y u u')) (hS : ∀ x ∈ S, rowL x.1 = rowL x.2) :
    ∑ x ∈ S, ‖(Y.tO u u').vec x.1‖ * ‖(Y.tO u u').vec x.2‖ ≤
      ∑ p ∈ S.attach.image (fun x => recP (hI := hI) x.1 (hS x.1 x.2)), Formalism.MainNotions.BridgeLemma.wP T p := by sorry
