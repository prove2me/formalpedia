-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Ib_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:21:34.471681+00:00
-- url     : https://prove2.me/submissions/63b0ad6e-33bf-44ab-ac27-0d3e0cc13427

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {D : D7} (L : SizeData₂ D) (K : Consts) (hK : K.Nonneg) (hrho : rho D K L.sc ≤ 1 / 7) :
    Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc * L.sc.b' / D.R.k ≤ L.sc.b' := by

  have hb : 0 < L.sc.b' := Formalism.BasicNotions.Scale.b'_pos (s := L.sc)
  have hK' := hK
  unfold Formalism.MainNotions.G.Consts.Nonneg at hK'
  obtain ⟨-, hrho0, -⟩ := hK'
  have hN : 0 ≤ Nstar D L.sc := by
    unfold Formalism.MainNotions.G.Nstar
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Formalism.MainNotions.J.delta1_pos L.sc).le
  have hxe : 0 ≤ L.sc.x ^ L.sc.eps := Real.rpow_nonneg (by linarith [L.sc.one_lt_alt]) _
  have hk : (0:ℝ) ≤ D.R.k := Nat.cast_nonneg _
  have hT : Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / D.R.k ≤ 1 := by
    rcases le_or_gt 0 (La K L.sc) with hLa | hLa
    · have hS2 : 0 ≤ K.rho * (N1 L.sc : ℝ) * La K L.sc / D.R.k :=
        div_nonneg (mul_nonneg (mul_nonneg hrho0 (Nat.cast_nonneg _)) hLa) hk
      unfold Formalism.MainNotions.G.rho at hrho
      have h4 : 4 * Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / D.R.k =
          4 * (Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / D.R.k) := by ring
      linarith
    · have h0 : Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hN hxe) hLa.le
      have := div_nonpos_of_nonpos_of_nonneg h0 hk
      linarith
  calc Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc * L.sc.b' / D.R.k
      = (Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc / D.R.k) * L.sc.b' := by ring
    _ ≤ 1 * L.sc.b' := mul_le_mul_of_nonneg_right hT hb.le
    _ = L.sc.b' := one_mul _
end Formalism.MainNotions.G.Joints
