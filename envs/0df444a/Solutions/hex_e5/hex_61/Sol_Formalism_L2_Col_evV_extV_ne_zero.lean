-- Prove2me | solution 1 for Formalism.L2.Col.evV_extV_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T07:14:29.023085+00:00
-- url     : https://prove2.me/submissions/aacc5217-716c-4320-aa83-d0febe9df667

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_e7.hex_0f.Thm_Formalism_L2_Col_evV_linearIndependent
import Theorems.hex_02.hex_cf.Thm_Formalism_L2_Col_extV_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (o : Frames (gramC J (embAt s emb))) : evV emb J lam s (extV K lam) ≠ 0 := by
  have hli : LinearIndependent K (fun _ : Unit => extV K lam) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fintype.sum_unique] at hg
    cases i
    exact (smul_eq_zero.mp hg).resolve_right (extV_ne_zero lam)
  have h := evV_linearIndependent emb J lam s o (fun _ : Unit => extV K lam) hli
  exact h.ne_zero ()
end Formalism.L2.Col
