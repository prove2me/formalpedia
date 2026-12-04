-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.classS_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:38:01.825522+00:00
-- url     : https://prove2.me/submissions/157d3296-d955-4bfb-8126-2e6e3a600d57

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_15.hex_d2.Thm_Formalism_L2_SG_LoopTieOf_ampSum_le_of_rows
import Theorems.hex_91.hex_cc.Thm_Formalism_L2_SG_LoopTieOf_rowBound_or
import Theorems.hex_d6.hex_66.Thm_Formalism_L2_SG_LoopTieOf_bigS_cls
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow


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
theorem _root_.solution (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C1 : ℝ} (L : LoopTie D large₂ T u u' C1) (C : ℝ)
    (hn : Formalism.MainNotions.BridgeLemma.RowsND T L C) (hd : Formalism.MainNotions.BridgeLemma.RowsDeg T L C) (s : ℕ) (h2 : 2 ≤ s) (hk : s ≤ D.R.k) :
    Formalism.L2.SG.RowsOther.ampSum (Y.tO u u') (LoopsCut.bigS (Y.tO u u') s) ≤
      massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u *
        (LatticeSumBounds.ndRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C) *
                         Formalism.MainNotions.BridgeLemma.rDD D u' +
          LatticeSumBounds.degRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (Formalism.MainNotions.BridgeLemma.XiB D large₂ u C)) := by
  exact ampSum_le_of_rows T hJ hW hC L _ _ (rowBound_or T L (hn s h2 hk) (hd s h2 hk)) _ (bigS_cls T s)
end Formalism.L2.SG.LoopTieOf
