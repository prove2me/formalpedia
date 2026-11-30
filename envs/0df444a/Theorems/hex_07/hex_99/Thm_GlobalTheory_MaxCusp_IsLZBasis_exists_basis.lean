-- Prove2me | Theorems.hex_07.hex_99.Thm_GlobalTheory_MaxCusp_IsLZBasis_exists_basis
-- name    : GlobalTheory.MaxCusp.IsLZBasis.exists_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:55:35.413261+00:00
-- url     : https://prove2.me/theorems/079965d2-b518-5d39-bf39-215183220764
-- title:
--   Is LZBasis: exists basis
-- statement:
--   The Is LZBasis construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L246-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsLZBasis.lean#L246-L267

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_14.hex_b4.Thm_GlobalTheory_TorusFourier_exists_basis
import Theorems.hex_59.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_FD_FixedPointImaginarySpan_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)

theorem GlobalTheory.MaxCusp.IsLZBasis.exists_basis {g : ℕ}
    {ω : Fin (d * d * Fintype.card X.Ψ) → X.Ψ → Fin d → Fin d → ℂ} (hω : IsLZBasis X g ω) :
    ∃ e : Basis (Fin (d * d * Fintype.card X.Ψ)) ℝ (hermSub X.Ψ d), (∀ j, (e j).1 = ω j) ∧
      Submodule.span ℤ (Set.range e) = latZ X d g := by sorry
