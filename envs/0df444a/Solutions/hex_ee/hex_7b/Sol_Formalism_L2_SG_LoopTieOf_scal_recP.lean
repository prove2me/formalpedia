-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.scal_recP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:06.823044+00:00
-- url     : https://prove2.me/submissions/3b3f82ae-1615-4166-98ff-0cd16077a9d7

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_d8.hex_9c.Thm_Formalism_L2_SG_LoopTieOf_eP_recP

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
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution {u u' : D.what₂.Word} (x : TT Y u u' × TT Y u u') (h : rowL x.1 = rowL x.2) :
    D.s.scalarPair (recP (hI := hI) x h) ↔ liftScalar x.1 x.2 := by
  rw [hI.scalarPair, eP_recP]
  exact (hF.pairIndep u u' _ _ x.1 x.2 (pairOf x h).2.choose.2 (pairOf x h).2.choose_spec.choose.2
    (pairOf x h).2.choose_spec.choose_spec h).2
end Formalism.L2.SG.LoopTieOf
