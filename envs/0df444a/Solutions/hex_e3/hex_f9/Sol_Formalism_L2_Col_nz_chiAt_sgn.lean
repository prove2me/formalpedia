-- Prove2me | solution 1 for Formalism.L2.Col.nz_chiAt_sgn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:35:49.4542+00:00
-- url     : https://prove2.me/submissions/2c100801-cad9-4310-9c0b-dae529f0beb9

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_b6.hex_e2.Thm_Formalism_L2_Col_sgnU_eq
import Theorems.hex_23.hex_6b.Thm_Formalism_L2_Col_nz_chi_neg_one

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
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
theorem _root_.solution {Ch : Chars X Pr R.m} (hPr : Pr.Ok) (hCh : Ch.Ok) (w : {w // w ∈ Pr.vGs}) (c : ℕ) (ε : ℤˣ) :
    chiAt Ch w c (sgnU _ ε) = 1 := by
  rcases sgnU_eq (𝓞 X.E ⧸ w.1.asIdeal) ε with h | h
  · rw [h, map_one]
  · rw [h]
    unfold chiAt extChi
    split_ifs
    · exact nz_chi_neg_one hPr hCh w _
    · rfl
end Formalism.L2.Col
