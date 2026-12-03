-- Prove2me | solution 1 for Formalism.L2.Col.RowPar.sgQ_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T06:51:24.696769+00:00
-- url     : https://prove2.me/submissions/f0ae4121-351e-421b-b433-8e868585473e

import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Theorems.hex_ed.hex_85.Thm_Formalism_L2_Col_RowPar_sgHC_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions
open Formalism.L2.Col.RowPar
variable {R : Ranks} (P : HCParam R)
namespace Formalism.L2.Col.RowPar
theorem _root_.solution (i : Fin (R.N R.m - 1)) : ∃ z : ℤ, (of P).sgQ i = z := by
  have hk3 := R.m_add_three_le_k
  obtain ⟨z, hz⟩ := sgHC_int P i.1
  have hN1 : 1 ≤ R.N R.m := by
    show 1 ≤ R.k + R.m * (R.t + 1)
    omega
  have hNq : ((R.N R.m : ℕ) : ℚ) = (R.k : ℚ) + (R.m : ℚ) * ((R.t : ℚ) + 1) := by
    show ((R.k + R.m * (R.t + 1) : ℕ) : ℚ) = _
    push_cast; ring
  have hrho : rhoVec (R.N R.m - 1) i = ((R.k : ℚ) + (R.m : ℚ) * ((R.t : ℚ) + 1) - 2) / 2 - ((i.1 : ℕ) : ℚ) := by
    unfold rhoVec
    rw [Nat.cast_sub hN1, hNq]
    ring
  obtain ⟨a, ha⟩ := R.k_even
  obtain ⟨b, hb⟩ := R.m_even
  have hk : (R.k : ℚ) = a + a := by exact_mod_cast ha
  have hm : (R.m : ℚ) = b + b := by exact_mod_cast hb
  refine ⟨z - ((a : ℤ) + (b : ℤ) * ((R.t : ℤ) + 1) - 1 - ((i.1 : ℕ) : ℤ)), ?_⟩
  show (of P).sgHC i.1 - rhoVec (R.N R.m - 1) i = _
  rw [hz, hrho, hk, hm]
  push_cast
  ring
end Formalism.L2.Col.RowPar
