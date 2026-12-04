-- Prove2me | Theorems.hex_05.hex_4d.Thm_Formalism_L2_Col_permutation_scalars_eq_one
-- name    : Formalism.L2.Col.permutation_scalars_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:56.708261+00:00
-- url     : https://prove2.me/theorems/054da77f-e2d4-5df5-9816-bc5ef64308c9
-- title:
--   Col: permutation scalars eq one
-- statement:
--   The Col construction uses the permutation scalars eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L219-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L219-L246

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {n : ℕ}
variable (κ : Type) [CommRing κ]
variable {κ}

theorem Formalism.L2.Col.permutation_scalars_eq_one {r : ℕ} {bl : List ℕ} (i0 : Fin n) (hi : i0.val < r) (s : Equiv.Perm (Fin n)) (u : Fin n → κ)
    (hfix : ∀ b : Fin n, b.val < r → s b = b) (hu0 : u i0 = 1) (M : Matrix (Fin n) (Fin n) κ)
    (hM : ∀ a b, M a b = if a = s b then u b else 0) (h : GL (Fin n) κ) (hh : h ∈ blockUT n κ r bl)
    (e : (nzA κ i0 hi).1 * h.1 = M * (nzA κ i0 hi).1) (b : Fin n) (hb : r ≤ b.val) : u b = 1 := by sorry
