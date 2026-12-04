-- Prove2me | Theorems.hex_37.hex_d4.Thm_Formalism_L2_SG_Pf_KernelOfEmbedding_pvalForm_holds
-- name    : Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:50:40.458815+00:00
-- url     : https://prove2.me/theorems/37d43bb5-54e1-5c36-9df2-f0799835cd2c
-- title:
--   Kernel Of Embedding: pval Form holds
-- statement:
--   The Kernel Of Embedding construction uses the pval Form holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairAmpConstWd.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairAmpConstWd.lean#L24-L25

import Mathlib
import Definitions.hex_9b.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsRf
import Definitions.hex_59.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCountEqHolds
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_70.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairAmpConstWd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KernelOfEmbedding
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X}
variable {hF : FinX Y} (W : WittDat X) (hI : SIso D.s (sOf hF))

theorem Formalism.L2.SG.Pf.KernelOfEmbedding.pvalForm_holds (hWD : Formalism.L2.SG.WuDecay.WuDecay X) : ∃ A : AmpDat X, PvalForm W hI A := by sorry
