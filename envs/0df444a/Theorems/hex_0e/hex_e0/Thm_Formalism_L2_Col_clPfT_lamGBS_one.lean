-- Prove2me | Theorems.hex_0e.hex_e0.Thm_Formalism_L2_Col_clPfT_lamGBS_one
-- name    : Formalism.L2.Col.clPfT_lamGBS_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:12:57.01648+00:00
-- url     : https://prove2.me/theorems/0ee0d15d-f89c-59e5-aa6c-2c67d07ad431
-- title:
--   Col: cl Pf T lam GBS one
-- statement:
--   The Col construction uses the cl Pf T lam GBS one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiTop.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawPhiTop.lean#L43-L57

import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_40.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiTop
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
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.clPfT_lamGBS_one (hq0 : (q : E) ≠ 0) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    {k₀ r t J n c : ℕ} (hk : k₀ ≤ n) (hkr : k₀ < r) (hJ : r + J * t ≤ n + c) :
    LocE.lamGBS q ψ₀ χ k₀ r t J n c (1 : Sp E (n + c) ≃ₗ[E] Sp E (n + c)).toLinearMap = 1 := by sorry
