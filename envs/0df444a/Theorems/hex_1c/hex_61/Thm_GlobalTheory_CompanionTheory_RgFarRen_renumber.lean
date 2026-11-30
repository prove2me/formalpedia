-- Prove2me | Theorems.hex_1c.hex_61.Thm_GlobalTheory_CompanionTheory_RgFarRen_renumber
-- name    : GlobalTheory.CompanionTheory.RgFarRen.renumber
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:54:00.23247+00:00
-- url     : https://prove2.me/theorems/1c611e50-28ba-5ee3-a8a8-7065d067ab51
-- title:
--   Rg Far Ren: renumber
-- statement:
--   The Rg Far Ren construction uses the renumber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VNormSqRenum.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VNormSqRenum.lean#L129-L137

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_e3.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_VNormSqRenum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFarRen
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight qdet qminor Tm sgn)
open CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (LocFin)
open PI.UpqRep (vNormSq rhoC nsq)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgFarRen.renumber : CompanionTheory.RgExh.U.Renumber := by sorry
