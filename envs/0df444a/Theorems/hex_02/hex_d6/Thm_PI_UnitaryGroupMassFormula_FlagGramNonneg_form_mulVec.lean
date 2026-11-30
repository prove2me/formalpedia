-- Prove2me | Theorems.hex_02.hex_d6.Thm_PI_UnitaryGroupMassFormula_FlagGramNonneg_form_mulVec
-- name    : PI.UnitaryGroupMassFormula.FlagGramNonneg.form_mulVec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:44:08.079403+00:00
-- url     : https://prove2.me/theorems/02d6eab6-f27a-4252-8734-07059feaead3
-- title:
--   Flag Gram Nonneg: form mul Vec
-- statement:
--   The Flag Gram Nonneg construction uses the form mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagGramNonnegativity/HasSignatureExistsNonneg.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagGramNonnegativity/HasSignatureExistsNonneg.lean#L14-L18

import Definitions.hex_48.hex_0c.Def_Formalism_PeriodIntegrals_FlagGramNonneg
import Definitions.hex_4d.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagGramNonnegativity_HasSignatureExistsNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PI.FlagGramNonneg
open scoped ComplexOrder
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FlagGramNonneg

theorem PI.UnitaryGroupMassFormula.FlagGramNonneg.form_mulVec {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) (B : Matrix m m ℂ)
    (u : n → ℂ) :
    star (A *ᵥ u) ⬝ᵥ (B *ᵥ (A *ᵥ u)) = star u ⬝ᵥ ((Aᴴ * B * A) *ᵥ u) := by sorry
