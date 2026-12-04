-- Prove2me | Theorems.hex_15.hex_a2.Thm_GlobalTheory_uLocDual_eq
-- name    : GlobalTheory.uLocDual_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:47:22.622835+00:00
-- url     : https://prove2.me/theorems/15a22eda-665d-530d-82ff-922fc9ae036e
-- title:
--   Global Theory: u Loc Dual eq
-- statement:
--   The Global Theory construction uses the u Loc Dual eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ULocDualHformOne.lean#L25-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ULocDualHformOne.lean#L25-L66

import Mathlib
import Definitions.hex_47.hex_9d.Def_Formalism_LocalToGlobal_HermitianForms_DefsGH
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ULocDualHformOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.UG Formalism.L2.Forms Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory

theorem GlobalTheory.uLocDual_eq : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (_ : ∀ x, σ (σ x) = x) (n : ℕ) [NeZero n] (p q : 𝓞 E) (_ : (p : E) ≠ 0) (_ : (q : E) = σ (p : E)),
    Submodule.span (𝓞 E) (dualSet (σ : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (rll_dLat n ((p : E)⁻¹))) = rll_dLat n (q : E) := by sorry
