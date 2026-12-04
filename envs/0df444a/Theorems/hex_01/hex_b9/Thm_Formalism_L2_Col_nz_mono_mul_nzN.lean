-- Prove2me | Theorems.hex_01.hex_b9.Thm_Formalism_L2_Col_nz_mono_mul_nzN
-- name    : Formalism.L2.Col.nz_mono_mul_nzN
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:43:58.11715+00:00
-- url     : https://prove2.me/theorems/01b9d200-a7bc-5bde-8553-ffe7e1ee47c5
-- title:
--   Col: nz mono mul nz N
-- statement:
--   The Col construction uses the nz mono mul nz N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L189-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L189-L197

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

theorem Formalism.L2.Col.nz_mono_mul_nzN {r : ℕ} (i0 : Fin n) (s : Equiv.Perm (Fin n)) (u : Fin n → κ) (M : Matrix (Fin n) (Fin n) κ)
    (hM : ∀ a b, M a b = if a = s b then u b else 0) (a c : Fin n) :
    (M * nzN κ n r i0) a c = if r ≤ (s⁻¹ a).val ∧ c = i0 then u (s⁻¹ a) else 0 := by sorry
