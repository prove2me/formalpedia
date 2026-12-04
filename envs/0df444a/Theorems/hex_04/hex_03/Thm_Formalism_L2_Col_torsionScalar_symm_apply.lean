-- Prove2me | Theorems.hex_04.hex_03.Thm_Formalism_L2_Col_torsionScalar_symm_apply
-- name    : Formalism.L2.Col.torsionScalar_symm_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:54:17.984667+00:00
-- url     : https://prove2.me/theorems/0403a3dc-f37c-5403-9b0e-387811952095
-- title:
--   Col: torsion Scalar symm apply
-- statement:
--   The Col construction uses the torsion Scalar symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L568-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L568-L573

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

theorem Formalism.L2.Col.torsionScalar_symm_apply (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) (n : ℕ)
    (ζ : NumberField.Units.torsion E) {z' : 𝓞 E} (hz' : z' * ((ζ : (𝓞 E)ˣ) : 𝓞 E) = 1) (x : Sp E n) :
    (v0sc hconj n ζ).1.symm x = z' • x := by sorry
