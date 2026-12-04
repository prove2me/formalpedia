-- Prove2me | Theorems.hex_06.hex_1f.Thm_Formalism_L2_SG_Pf_OrderedProducts_eW_loc
-- name    : Formalism.L2.SG.Pf.OrderedProducts.eW_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:04:34.100958+00:00
-- url     : https://prove2.me/theorems/061f3160-c64c-57ca-b1ba-0ca7e5c0c68b
-- title:
--   Ordered Products: e W loc
-- statement:
--   The Ordered Products construction uses the e W loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean#L290-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ThmBTies.lean#L290-L304

import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cc.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmBUse
import Definitions.hex_ce.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBTies
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.OrderedProducts
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.BesselShellMomentBounds Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.L2.SG.Pf.OrderedProducts.eW_loc (v : D.what₂.Tau) : ∀ (L : List (D.host.E × ℕ)) (a : ℕ), (∀ b ∈ L, 1 ≤ b.2) →
    a + (L.map Prod.snd).sum ≤ D.R.rS + 1 →
    oprod (eG D.R.rS) a (locBlocksFrom D (rhoReal D) v a L) =
      oprod (fun j b => ((D.host.rdE ^ (2 * D.R.rS + 1 + b.2 - 2 * j))⁻¹ * ‖plEmb D v b.1‖) ^
        (2 * b.2 * (2 * (D.R.rS + 1 - j) + b.2 - 1))) a L
  := by sorry
