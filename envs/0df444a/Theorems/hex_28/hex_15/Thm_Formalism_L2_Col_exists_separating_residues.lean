-- Prove2me | Theorems.hex_28.hex_15.Thm_Formalism_L2_Col_exists_separating_residues
-- name    : Formalism.L2.Col.exists_separating_residues
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:17.493326+00:00
-- url     : https://prove2.me/theorems/2815822f-4e27-59dc-89f3-ce41a7ed3b0e
-- title:
--   Col: exists separating residues
-- statement:
--   The Col construction uses the exists separating residues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L1126-L1203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L1126-L1203

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.exists_separating_residues (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) (w : HeightOneSpectrum (𝓞 E))
    (r : ℕ) (hcard : r * Nat.card (NumberField.Units.torsion E) < Nat.card (𝓞 E ⧸ w.asIdeal)) :
    ∃ c : ℕ → 𝓞 E, (∀ i < r, c i ∉ w.asIdeal) ∧
      ∀ i i', i < r → i' < r → ∀ z : 𝓞 E, star ((z : 𝓞 E) : E) * ((z : 𝓞 E) : E) = 1 →
        c i' - z * c i ∈ w.asIdeal → i' = i := by sorry
