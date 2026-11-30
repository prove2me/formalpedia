-- Prove2me | Theorems.hex_39.hex_65.Thm_GlobalTheory_SW_KernSym_expM_swap
-- name    : GlobalTheory.SW.KernSym.expM_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:45:19.527408+00:00
-- url     : https://prove2.me/theorems/3965080e-7bea-5d9a-bd53-cb31bf95cc26
-- title:
--   Kern Sym: exp M swap
-- statement:
--   The Kern Sym construction uses the exp M swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L90-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/KernInvariantSymmPos.lean#L90-L115

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSym
noncomputable section
variable {r : ℕ}
local notation "Mat" => Matrix (Fin r) (Fin r) ℂ

theorem GlobalTheory.SW.KernSym.expM_swap {κ : ℂ} {G S A B : Mat} (hκ : conj κ = -κ) (hG : Gᴴ = G) (hS : cj S = S)
    (hS' : Sᵀ = S) (hd : G.det ≠ 0) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    (h : A * Gᵀ⁻¹ * Bᵀ * S = S * (A * Gᵀ⁻¹ * Bᵀ)) :
    expM κ G S (cj B) (cj A) = (expM κ G S A B)ᴴ := by sorry
