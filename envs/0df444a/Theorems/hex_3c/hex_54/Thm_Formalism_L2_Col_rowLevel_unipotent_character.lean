-- Prove2me | Theorems.hex_3c.hex_54.Thm_Formalism_L2_Col_rowLevel_unipotent_character
-- name    : Formalism.L2.Col.rowLevel_unipotent_character
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:02:28.316563+00:00
-- url     : https://prove2.me/theorems/3c544031-371b-5839-9fe4-3fced7cde6d1
-- title:
--   Col: row Level unipotent character
-- statement:
--   The Col construction uses the row Level unipotent character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L158-L161

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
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
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (w : {w // w ∈ Pr.vGs})

theorem Formalism.L2.Col.rowLevel_unipotent_character (M : GL (Fin (R.N R.m - 1)) (𝓞 X.E ⧸ w.1.asIdeal)) (h1 : M ∈ (rowTyG Ch (rP0 Ch) w).H)
    (h2 : M ∈ HJ (𝓞 X.E ⧸ w.1.asIdeal) (R.N R.m - 1) R.r R.t R.m) :
    (rowTyG Ch (rP0 Ch) w).lam ⟨M, h1⟩ = lamJ (Ch.psi0 w) (chiAt Ch w) (R.N R.m - 1) R.r R.t R.m ⟨M, h2⟩ := by sorry
