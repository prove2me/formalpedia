-- Prove2me | Theorems.hex_1e.hex_41.Thm_GlobalTheory_CompanionTheory_RgExhFarReg_lktExists
-- name    : GlobalTheory.CompanionTheory.RgExhFarReg.lktExists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:54:46.832212+00:00
-- url     : https://prove2.me/theorems/1e4130a1-8a85-55e1-a7a3-8c8028cf4cfe
-- title:
--   Rg Exh Far Reg: lkt Exists
-- statement:
--   The Rg Exh Far Reg construction uses the lkt Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DominantOfKHighest.lean#L65-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DominantOfKHighest.lean#L65-L84

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_20.hex_d0.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantCompactSpan
import Definitions.hex_9c.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPowEqZero
import Definitions.hex_27.hex_3d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DominantOfKHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhFarReg
open Finset
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (LocFin)
open PI.UpqRep (vNormSq rhoC nsq)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgExhFarReg.lktExists : LKTExists := by sorry
