-- Prove2me | Theorems.hex_13.hex_76.Thm_Formalism_MainNotions_ColumnSystems_Pf_expFact_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.expFact_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:36:41.866217+00:00
-- url     : https://prove2.me/theorems/1376d7eb-3794-5c88-b64a-5e6d8eccc862
-- title:
--   Pf: exp Fact mul
-- statement:
--   The Pf construction uses the exp Fact mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Kummer.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Kummer.lean#L65-L81

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.expFact_mul {ι : Type*} [Fintype ι] {n : ℕ} (p : ℕ) (d : ι → ℕ) (μ : ι × Fin n →₀ ℕ)
    (hμ : ∀ x, multideg μ x = d x) :
    ∃ M : ℕ, M ≠ 0 ∧ expFact μ * M = ∏ x, (d x).factorial ∧
      M.factorization p ≤ ∑ x, (n - 1) * Nat.log p (d x) := by sorry
