-- Prove2me | solution 1 for Formalism.L2.Col.nz_fine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T18:24:03.024477+00:00
-- url     : https://prove2.me/submissions/a0743964-9e3a-41b4-b61b-745af768da59

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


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
namespace Formalism.L2.Col
theorem _root_.solution {r : ℕ} {bl : List ℕ} (s : Equiv.Perm (Fin n)) (h : ∀ b : Fin n, fine r bl (s b).val = fine r bl b.val) :
    (∀ b : Fin n, b.val < r → s b = b) ∧ ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val := by
  have key : ∀ b : Fin n, (b.val < r → s b = b) ∧ coarse r bl (s b).val = coarse r bl b.val := by
    intro b
    have hb := h b
    unfold fine at hb
    by_cases h1 : b.val < r
    · rw [if_pos h1] at hb
      by_cases h2 : (s b).val < r
      · rw [if_pos h2] at hb
        have : s b = b := Fin.ext hb
        exact ⟨fun _ => this, by rw [this]⟩
      · rw [if_neg h2] at hb
        omega
    · rw [if_neg h1] at hb
      by_cases h2 : (s b).val < r
      · rw [if_pos h2] at hb
        omega
      · rw [if_neg h2] at hb
        refine ⟨fun h => absurd h h1, ?_⟩
        rw [coarse_of_le (Nat.not_lt.mp h2), coarse_of_le (Nat.not_lt.mp h1)]
        omega
  exact ⟨fun b => (key b).1, fun b => (key b).2⟩
end Formalism.L2.Col
