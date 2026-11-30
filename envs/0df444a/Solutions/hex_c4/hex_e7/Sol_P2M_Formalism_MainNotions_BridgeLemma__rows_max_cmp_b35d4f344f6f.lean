-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_max_cmp_b35d4f344f6f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:04:14.895624+00:00
-- url     : https://prove2.me/submissions/1f57f066-f823-47e5-91a4-f37470341886

import Definitions.hex_8f.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDef
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_29.hex_ec.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsTrm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution {b x c Ch M : ℝ} (hb : 1 ≤ b) (hx : 0 ≤ x) (hM : 0 ≤ M) :
    max 1 (x / b ^ (c * M)) ≤ b ^ (max (Ch - c) 0 * M) * max 1 (x / b ^ (Ch * M)) := by
  have hb0 : 0 < b := by linarith
  have hpos : ∀ y : ℝ, 0 < b ^ y := fun y => Real.rpow_pos_of_pos hb0 y
  have he : 0 ≤ max (Ch - c) 0 * M := mul_nonneg (le_max_right _ _) hM
  have hbe : 1 ≤ b ^ (max (Ch - c) 0 * M) := Real.one_le_rpow hb he
  have hy : 0 ≤ x / b ^ (Ch * M) := div_nonneg hx (hpos _).le
  have hexp : Ch * M - c * M ≤ max (Ch - c) 0 * M := by
    have e1 : Ch * M - c * M = (Ch - c) * M := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hM
  have h1 : x / b ^ (c * M) = b ^ (Ch * M - c * M) * (x / b ^ (Ch * M)) := by
    have n1 := (hpos (c * M)).ne'
    have n2 := (hpos (Ch * M)).ne'
    rw [Real.rpow_sub hb0]
    field_simp
  apply max_le
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ b ^ (max (Ch - c) 0 * M) * max 1 (x / b ^ (Ch * M)) :=
        mul_le_mul hbe (le_max_left _ _) zero_le_one (by linarith)
  · calc x / b ^ (c * M) = b ^ (Ch * M - c * M) * (x / b ^ (Ch * M)) := h1
      _ ≤ b ^ (max (Ch - c) 0 * M) * (x / b ^ (Ch * M)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hb hexp) hy
      _ ≤ b ^ (max (Ch - c) 0 * M) * max 1 (x / b ^ (Ch * M)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (hpos _).le
end Formalism.MainNotions.BridgeLemma₂
