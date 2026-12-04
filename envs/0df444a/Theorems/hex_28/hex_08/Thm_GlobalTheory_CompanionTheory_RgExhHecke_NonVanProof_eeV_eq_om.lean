-- Prove2me | Theorems.hex_28.hex_08.Thm_GlobalTheory_CompanionTheory_RgExhHecke_NonVanProof_eeV_eq_om
-- name    : GlobalTheory.CompanionTheory.RgExhHecke.NonVanProof.eeV_eq_om
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:18:28.165502+00:00
-- url     : https://prove2.me/theorems/28086bfa-090c-59ab-9a2e-314a060d1ccf
-- title:
--   Non Van Proof: ee V eq om
-- statement:
--   The Non Van Proof construction uses the ee V eq om property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeNonVanishing.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/HeckeNonVanishing.lean#L15-L17

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_cc.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantEquality
import Definitions.hex_43.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishing
import Theorems.hex_88.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliAPlus
import Theorems.hex_0c.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliExpand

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.NonVanProof
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open Formalism.REAL (GlRel qdet)
open ReciprocityTheory.ChartRestriction.DS.Lap.Capelli (cminor capelliC capEntry nnPlus eeV capelliAPlus capelliExpand)

theorem GlobalTheory.CompanionTheory.RgExhHecke.NonVanProof.eeV_eq_om {n : ℕ} (X : GMod n) : eeV X.E = om X := by sorry
