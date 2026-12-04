-- Prove2me | Theorems.hex_15.hex_d2.Thm_Formalism_L2_SG_LoopTieOf_ampSum_le_of_rows
-- name    : Formalism.L2.SG.LoopTieOf.ampSum_le_of_rows
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:34:21.008273+00:00
-- url     : https://prove2.me/theorems/15d2380e-62ad-5849-80df-28d8d802fcaa
-- title:
--   Loop Tie Of: amp Sum le of rows
-- statement:
--   The Loop Tie Of construction uses the amp Sum le of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L167-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LoopTieOf.lean#L167-L183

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
open Formalism.MainNotions.BridgeLemma

theorem Formalism.L2.SG.LoopTieOf.ampSum_le_of_rows (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C1 : ℝ} (L : LoopTie D large₂ T u u' C1) (Q : D.s.Pair u u' → Prop) (B : ℝ)
    (hB : RowBound T L Q B) (Q' : Set (TT Y u u' × TT Y u u'))
    (hQ : ∀ x ∈ Q', ∃ h : rowL x.1 = rowL x.2, Q (recP (hI := hI) x h)) :
    Formalism.L2.SG.RowsOther.ampSum (Y.tO u u') Q' ≤ massRows D L.F0 L.what₂ * dimPi (hc := D.hcW) u * B := by sorry
