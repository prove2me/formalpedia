-- Prove2me | Theorems.hex_19.hex_f2.Thm_GlobalTheory_HodgeDomain_BdData_ratios_moeb
-- name    : GlobalTheory.HodgeDomain.BdData.ratios_moeb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:38:27.105952+00:00
-- url     : https://prove2.me/theorems/19f26a79-ee87-5d71-b71d-198e2e3fe1dd
-- title:
--   Bd Data: ratios moeb
-- statement:
--   The Bd Data construction uses the ratios moeb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L355-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/CurvNormNonneg.lean#L355-L364

import Mathlib
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_8c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HPInvEqForm
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CurvNormNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.HodgeDomain
variable {ι : Type} [Fintype ι] {p q : ℕ}
open GlobalTheory.HodgeDomain.BdData
variable {Γ : Subgroup (ι → GL (Fin p ⊕ Fin q) ℂ)} (B : BdData ι p q Γ)

theorem GlobalTheory.HodgeDomain.BdData.ratios_moeb (hΓ : Γ ≤ UpqI ι p q) (c : ι → ℝ) {γ : ι → GL (Fin p ⊕ Fin q) ℂ} (hγ : γ ∈ Γ) {z : Pt ι p q}
    (hz : z ∈ DomI ι p q) : ratios (hodgeI c (moebI γ z)) (B.met (moebI γ z)) = ratios (hodgeI c z) (B.met z) := by sorry
