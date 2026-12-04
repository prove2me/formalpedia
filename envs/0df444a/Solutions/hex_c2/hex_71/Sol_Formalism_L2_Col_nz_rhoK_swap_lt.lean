-- Prove2me | solution 1 for Formalism.L2.Col.nz_rhoK_swap_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:52:57.14559+00:00
-- url     : https://prove2.me/submissions/d1a105c8-d4fe-4463-85b3-7ca86596291b

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Theorems.hex_74.hex_80.Thm_Formalism_L2_Col_nz_sqAct_swap
import Theorems.hex_6e.hex_ce.Thm_Formalism_L2_Col_nz_prod_zpow
import Theorems.hex_54.hex_45.Thm_Formalism_L2_Col_nz_ten_smul
import Theorems.hex_d9.hex_20.Thm_Formalism_L2_DIV_actTen
import Theorems.hex_ff.hex_34.Thm_Formalism_L2_DIV_rhoK_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) {a b : Fin n} (hab : a < b) (h : ∀ τ, (lam τ).w a = (lam τ).w b) :
    rhoK lam (fun _ => permGL K (Equiv.swap a b)) (nzExt K lam) = ((-1 : K) ^ ∑ τ, (lam τ).w b) • nzExt K lam := by
  apply Subtype.ext
  rw [rhoK_coe]
  show actP lam (fun _ => permGL K (Equiv.swap a b)) (ten fun τ => extremal K n (lam τ)) =
    ((-1 : K) ^ ∑ τ, (lam τ).w b) • ten fun τ => extremal K n (lam τ)
  rw [actTen K ι n lam]
  have h1 : (fun τ => sqAct K n (lam τ) (permGL K (Equiv.swap a b)) (extremal K n (lam τ))) =
      fun τ => ((-1 : K) ^ (lam τ).w b) • extremal K n (lam τ) :=
    funext fun τ => nz_sqAct_swap K (lam τ) hab (h τ)
  rw [h1, nz_ten_smul, nz_prod_zpow K (-1) (by norm_num)]
end Formalism.L2.Col
