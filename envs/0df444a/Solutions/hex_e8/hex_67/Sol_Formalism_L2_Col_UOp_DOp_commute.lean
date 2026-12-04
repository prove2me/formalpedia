-- Prove2me | solution 1 for Formalism.L2.Col.UOp_DOp_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:46:31.417073+00:00
-- url     : https://prove2.me/submissions/b40f0e8e-91b5-4a3f-97b1-8a0cb97a0377

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_f6.hex_85.Thm_Formalism_L2_Col_UG_DG_comm
import Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (j : ℕ) {P P' : {P // P ∈ Pr.vT u}} (hne : P ≠ P') :
    Commute (UOp W Ch u j P) (DOp W Ch u j P') := by
  have h1 := T_unif hX hPr u P
  have h2 := T_unif hX hPr u P'
  exact UG_DG_comm _ _ (moveHyp_of_ok hPr u P) (moveHyp_of_ok hPr u P') hne h1.1 h1.2 h2.1 h2.2
end Formalism.L2.Col
