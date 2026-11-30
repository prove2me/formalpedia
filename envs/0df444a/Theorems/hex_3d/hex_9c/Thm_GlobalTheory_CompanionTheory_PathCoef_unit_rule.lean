-- Prove2me | Theorems.hex_3d.hex_9c.Thm_GlobalTheory_CompanionTheory_PathCoef_unit_rule
-- name    : GlobalTheory.CompanionTheory.PathCoef.unit_rule
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:57:50.089274+00:00
-- url     : https://prove2.me/theorems/3d9c4da2-314f-562e-a678-8bcad835420d
-- title:
--   Path Coef: unit rule
-- statement:
--   The Path Coef construction uses the unit rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentLeftRule.lean#L195-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/NilpotentLeftRule.lean#L195-L219

import Mathlib
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_b9.hex_8d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_InvMulSelfOfMemIndefiniteUnitary
import Definitions.hex_41.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_NilpotentLeftRule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PathCoef
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Base
variable {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem GlobalTheory.CompanionTheory.PathCoef.unit_rule (hσ : IsURepOn (UJset ε) σ) (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (ξ u : D)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) (a b : Fin n) :
    ⟪(ξ : H), σ g ((E a b u : D) : H)⟫_ℂ =
      ∑ p, ∑ q, (g * Matrix.single a b (1 : ℂ) * g⁻¹) p q *
        ((if ε p = ε q then 1 else -1) * ⟪((E q p ξ : D) : H), σ g u⟫_ℂ) := by sorry
