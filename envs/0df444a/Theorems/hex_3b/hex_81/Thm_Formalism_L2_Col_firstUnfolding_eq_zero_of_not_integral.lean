-- Prove2me | Theorems.hex_3b.hex_81.Thm_Formalism_L2_Col_firstUnfolding_eq_zero_of_not_integral
-- name    : Formalism.L2.Col.firstUnfolding_eq_zero_of_not_integral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:32:48.671559+00:00
-- url     : https://prove2.me/theorems/3b8142e2-71e0-5420-95a4-60b6a4c0abde
-- title:
--   Col: first Unfolding eq zero of not integral
-- statement:
--   The Col construction uses the first Unfolding eq zero of not integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L348-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FirstUnfoldingEqZeroOfNotIntegral.lean#L348-L363

import Definitions.hex_9d.hex_90.Def_Formalism_LocalToGlobal_Columns_OcbBEntEntB
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K L : Type} [Field E] [NumberField E] [Field K] [CharZero K] [Field L] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.firstUnfolding_eq_zero_of_not_integral {n' c' n c : ℕ} (hc' : c' = c + 1) (Ψ : Loc.SF E K (n' + c') (n + c))
    (hsupp : ∀ y, Ψ y ≠ 0 → ∀ l s, l < n + c → s < n' + c' → IntAt P (ocbBEnt n' n q y l s))
    (psi : E → K) (vals : Finset E) (wt : K) (xj : (Fin n' → E) →ₗ[E] (Fin n → E)) (hx : ¬ ocbXInt P xj) :
    Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Ψ xj = 0 := by sorry
