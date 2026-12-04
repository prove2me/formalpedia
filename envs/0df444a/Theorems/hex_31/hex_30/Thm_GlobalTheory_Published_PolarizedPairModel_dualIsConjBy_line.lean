-- Prove2me | Theorems.hex_31.hex_30.Thm_GlobalTheory_Published_PolarizedPairModel_dualIsConjBy_line
-- name    : GlobalTheory.Published.PolarizedPairModel.dualIsConjBy_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:48:04.812858+00:00
-- url     : https://prove2.me/theorems/3130d8b9-c3f8-5dd8-9e9b-f2f41f796a65
-- title:
--   Polarized Pair Model: dual Is Conj By line
-- statement:
--   The Polarized Pair Model construction uses the dual Is Conj By line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean#L93-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisGeometry₂/PolarizedPairLineIff.lean#L93-L96

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PolarizedPairModel
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem GlobalTheory.Published.PolarizedPairModel.dualIsConjBy_line (ξ ψ : HChar L) : DualIsConjBy (line ξ) ψ ↔
    ∀ o : Op L 1, opMul (ξ * ψ⁻¹) o * opMul ξ (conjOp o) = 1 ∧ opAdd (ξ * ψ⁻¹) o + opAdd ξ (conjOp o) = 0 := by sorry
