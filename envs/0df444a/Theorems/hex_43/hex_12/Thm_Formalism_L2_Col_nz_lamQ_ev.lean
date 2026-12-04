-- Prove2me | Theorems.hex_43.hex_12.Thm_Formalism_L2_Col_nz_lamQ_ev
-- name    : Formalism.L2.Col.nz_lamQ_ev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:36:54.377829+00:00
-- url     : https://prove2.me/theorems/4312eb1c-eda5-5873-acab-90da473dd2ac
-- title:
--   Col: nz lam Q ev
-- statement:
--   The Col construction uses the nz lam Q ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZ.lean#L95-L103

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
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
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.nz_lamQ_ev {a b : ℕ} (hn : n ≤ a + b) (s : Equiv.Perm (Fin n)) (hfix : ∀ x : Fin n, x.val < a → s x = x) :
    ∃ ε : ℤˣ, ∀ (κ : Type) [CommRing κ] (ξ : κˣ →* Kˣ),
      (⟨HQ κ n a b, lamQ ξ n a b⟩ : Lev κ K n).ev (permGL κ s) = ξ (sgnU κ ε) := by sorry
