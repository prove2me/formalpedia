-- Prove2me | Theorems.hex_36.hex_99.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_coeff_subst_eq_sum
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.coeff_subst_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T08:39:58.77508+00:00
-- url     : https://prove2.me/theorems/3699d691-69b8-41ca-b921-5f49127d09d6
-- title:
--   Row Tie PE0: coeff subst eq sum
-- statement:
--   The Row Tie PE0 construction uses the coeff subst eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L324-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L324-L341

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.coeff_subst_eq_sum [Finite σ] {τ : Type} {a : σ → MvPowerSeries τ C}
    (ha : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ C) (μ : τ →₀ ℕ) :
    coeff μ (subst a f) = ∑ d ∈ (Finsupp.finite_of_degree_le (σ := σ) (Finsupp.degree μ)).toFinset,
      coeff d f * coeff μ (d.prod fun s e => a s ^ e) := by sorry
