-- Prove2me | Theorems.hex_0c.hex_36.Thm_Formalism_L2_Col_torsionLevelElement_scalar_val
-- name    : Formalism.L2.Col.torsionLevelElement_scalar_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:54:02.858895+00:00
-- url     : https://prove2.me/theorems/0c368181-60cd-5024-b023-382ddedd997a
-- title:
--   Col: torsion Level Element scalar val
-- statement:
--   The Col construction uses the torsion Level Element scalar val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L575-L579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L575-L579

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

theorem Formalism.L2.Col.torsionLevelElement_scalar_val (n : ℕ) (SG : Finset (HeightOneSpectrum (𝓞 E))) (ζ : NumberField.Units.torsion E) (w : SG) :
    Units.val (v0kG n SG ∅ 0 ζ w) = Matrix.diagonal fun _ => Ideal.Quotient.mk w.1.asIdeal ((ζ : (𝓞 E)ˣ) : 𝓞 E) := by sorry
