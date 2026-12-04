-- Prove2me | Theorems.hex_24.hex_73.Thm_Formalism_L2_SG_WConst_block_prod
-- name    : Formalism.L2.SG.WConst.block_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:16:03.719158+00:00
-- url     : https://prove2.me/theorems/2473465c-3a9d-56ff-9f33-35195919b17b
-- title:
--   WConst: block prod
-- statement:
--   The WConst construction uses the block prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstB.lean#L79-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/WeightConstB.lean#L79-L110

import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_ff.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstB
import Theorems.hex_25.hex_6c.Thm_Formalism_FourierDecayAlt_P_G4_block_prod
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.SG.WConst.block_prod (b s : ℕ) (hs : 1 ≤ s) (k : ℕ) (t : D.host.E) :
    ∏ v : InfinitePlace X.B.I.F, ((D.host.rdE ^ (2 * (D.R.rS + 1) - b - (b + s - 1)))⁻¹ *
        ‖X.B.I.φ v (X.ιE.symm ((-1) ^ k * t))‖) ^ (2 * s * (2 * (D.R.rS + 1 - (b + s - 1)) + s - 1)) =
      (Formalism.L2.SG.DataInst.gNorm D)⁻¹ ^ (s * (2 * (D.R.rS + 1 - (b + s - 1)) + s - 1)) *
        (Formalism.L2.SG.DataInst.nrm (D := D) (nu D.R.rS b (b + s - 1)) t ^
          (s * (D.R.rS + 1 - (b + s - 1)) + s * (s - 1) / 2)) ^ 2 := by sorry
