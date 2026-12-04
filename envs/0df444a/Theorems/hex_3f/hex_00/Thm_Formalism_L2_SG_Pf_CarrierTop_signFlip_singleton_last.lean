-- Prove2me | Theorems.hex_3f.hex_00.Thm_Formalism_L2_SG_Pf_CarrierTop_signFlip_singleton_last
-- name    : Formalism.L2.SG.Pf.CarrierTop.signFlip_singleton_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:26:26.716166+00:00
-- url     : https://prove2.me/theorems/3f002e14-fdbb-5d4c-89ef-13853d357487
-- title:
--   Carrier Top: sign Flip singleton last
-- statement:
--   The Carrier Top construction uses the sign Flip singleton last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L166-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L166-L167

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
import Definitions.hex_d4.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SmoothBigCellSectionsExist
import Definitions.hex_80.hex_3e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open Formalism.MainNotions.S (Point ptMat ptEntry)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierTop
open Formalism.L2.SG.RealObj
open Formalism.L2.SG.DataInst

theorem Formalism.L2.SG.Pf.CarrierTop.signFlip_singleton_last {K : Type} [Ring K] (r : ℕ) (t : K) : signAux r (r + 1) [(1, t)] = [(1, t)] := by sorry
