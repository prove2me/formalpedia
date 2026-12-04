-- Prove2me | Theorems.hex_13.hex_1b.Thm_Formalism_L2_SG_Pf_CarrierTop_dl_diag
-- name    : Formalism.L2.SG.Pf.CarrierTop.dl_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:10:51.381422+00:00
-- url     : https://prove2.me/theorems/131b1856-dc85-5410-a12c-f11714d8c0be
-- title:
--   Carrier Top: dl diag
-- statement:
--   The Carrier Top construction uses the dl diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L30-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierTop.lean#L30-L40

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
variable {r : ℕ}

theorem Formalism.L2.SG.Pf.CarrierTop.dl_diag (a b : Fin (r + 1) → ℂ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) {l : ℕ} (hl : l ≤ r + 1) :
    RealObj.Dl (Matrix.diagonal a * Z * Matrix.diagonal b) l =
      (∏ i : Fin l, a (Fin.castLE hl i)) * (∏ i : Fin l, b (Fin.castLE hl i)) * RealObj.Dl Z l := by sorry
