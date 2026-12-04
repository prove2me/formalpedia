-- Prove2me | solution 1 for Formalism.L2.Col.rowTyQ_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:02:28.922555+00:00
-- url     : https://prove2.me/submissions/f9d963cf-2e6e-4b18-bb1e-8cb9749c5f82

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Theorems.hex_c6.hex_53.Thm_Formalism_L2_Col_resChar_QE_ne
import Theorems.hex_da.hex_f8.Thm_Formalism_L2_Col_lamQ_ne_one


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.EigenvalueLevelCeiling
variable {X : Fields} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
variable {sel}
namespace Formalism.L2.Col
theorem _root_.solution (R : Ranks) (hX : X.Ok) (hsel : IsSel X sel) (P : QE sel (mu : Chr X.F X.E X.K)) :
    (rowTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) P).lam ≠ 1 ∧
    (mtTyQ R (mu : Chr X.F X.E X.K) (QE sel (mu : Chr X.F X.E X.K)) P).lam ≠ 1 := by
  have ht : 0 < R.t := by have := R.rank_add_five_le; omega
  have hm : 0 < R.m := by have := R.two_le_m; omega
  constructor
  · intro h
    exact lamQ_ne_one (Nat.mul_pos hm ht) (le_of_eq (rank_X'_eq R).symm) (resChar_QE_ne mu hX hsel P.1 P.2) (inv_eq_one.mp h)
  · exact lamQ_ne_one ht le_rfl (resChar_QE_ne mu hX hsel P.1 P.2)
end Formalism.L2.Col
