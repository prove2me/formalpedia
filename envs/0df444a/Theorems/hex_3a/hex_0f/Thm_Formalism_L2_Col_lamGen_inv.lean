-- Prove2me | Theorems.hex_3a.hex_0f.Thm_Formalism_L2_Col_lamGen_inv
-- name    : Formalism.L2.Col.lamGen_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:25:45.639503+00:00
-- url     : https://prove2.me/theorems/3a0f3e88-ff8e-598c-a88c-5a77a79591fe
-- title:
--   Col: lam Gen inv
-- statement:
--   The Col construction uses the lam Gen inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L143-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsLemmas.lean#L143-L147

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
variable {κ K : Type} [CommRing κ] [Field K] {n r : ℕ}

theorem Formalism.L2.Col.lamGen_inv (ψ : AddChar κ K) (χ : ℕ → κˣ →* Kˣ) (a : ℕ) (bl : List ℕ) (S : Finset ℕ) :
    lamGen ψ⁻¹ (fun s => (χ s)⁻¹) n a bl S = (lamGen ψ χ n a bl S)⁻¹ := by sorry
