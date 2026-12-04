-- Prove2me | Theorems.hex_06.hex_a0.Thm_Formalism_L2_Col_inverseTranspose_scalars
-- name    : Formalism.L2.Col.inverseTranspose_scalars
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:54:19.066935+00:00
-- url     : https://prove2.me/theorems/06a0e33e-3a5e-5201-8091-b21b660c806c
-- title:
--   Col: inverse Transpose scalars
-- statement:
--   The Col construction uses the inverse Transpose scalars property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L669-L677
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L669-L677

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {K : Type} [Field K] {ι : Type} [Fintype ι] {n : ℕ} [NeZero n]
omit [NeZero n]

theorem Formalism.L2.Col.inverseTranspose_scalars (t : ι → Kˣ) :
    invTrK (fun τ => (brpSc K (t τ) : GL (Fin n) K)) = fun τ => (brpSc K (t τ)⁻¹ : GL (Fin n) K) := by sorry
