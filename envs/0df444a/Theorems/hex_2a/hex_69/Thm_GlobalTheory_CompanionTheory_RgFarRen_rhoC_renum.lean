-- Prove2me | Theorems.hex_2a.hex_69.Thm_GlobalTheory_CompanionTheory_RgFarRen_rhoC_renum
-- name    : GlobalTheory.CompanionTheory.RgFarRen.rhoC_renum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:54:08.661515+00:00
-- url     : https://prove2.me/theorems/2a69ff9a-2c9b-5558-b681-c433ac9eabf3
-- title:
--   Rg Far Ren: rho C renum
-- statement:
--   The Rg Far Ren construction uses the rho C renum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VNormSqRenum.lean#L70-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/VNormSqRenum.lean#L70-L103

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

theorem GlobalTheory.CompanionTheory.RgFarRen.rhoC_renum {ε : Fin n → Bool} {s : Equiv.Perm (Fin n)}
    (hs : ∀ a b, a < b → ε (s a) = ε (s b) → s a < s b) : rhoC (ε ∘ s) = rhoC ε ∘ s := by sorry
