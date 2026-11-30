-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EtaDelta.d_Fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:06:37.107735+00:00
-- url     : https://prove2.me/submissions/eb4c8923-512a-411b-abbf-5f2c3672a654

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
import Theorems.hex_2e.hex_cc.Thm_LateralTheory_EtaleFoundations_EtaDelta_d_ev
import Theorems.hex_03.hex_ca.Thm_P2M_LateralTheory_EtaleFoundations_EtaDelta_bd_zero__2d7b4ed28ad2
import Theorems.hex_ac.hex_5f.Thm_LateralTheory_EtaleFoundations_EtaDelta_mul_zsmul_left
import Theorems.hex_08.hex_3a.Thm_LateralTheory_EtaleFoundations_EtaDelta_mul_zsmul_right
import Theorems.hex_ef.hex_64.Thm_LateralTheory_EtaleFoundations_AWLeib_mul_bd_left
import Theorems.hex_96.hex_af.Thm_LateralTheory_EtaleFoundations_AWLeib_mul_bd_right
import Theorems.hex_86.hex_9c.Thm_LateralTheory_EtaleFoundations_AWLeib_mul_congr
import Theorems.hex_b1.hex_7c.Thm_LateralTheory_EtaleFoundations_AWLeib_secmap_zsmul
import Theorems.hex_20.hex_5c.Thm_LateralTheory_KummerTheory_AW_bd_congr
import Theorems.hex_7d.hex_aa.Thm_P2M_LateralTheory_EtaleFoundations_AWLeib_leib__661b4292dc1f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.EtaDelta
theorem _root_.solution {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m : ℤ} (α : Cocycle ((chains R).obj E) I n)
    (β : Cocycle ((chains R).obj E) J m) (U : Scheme.{0}) (s t : ℤ) (hst : s + 1 = t) (p r : ℕ)
    (y : Sx E p U) (z : Sx E r U) :
    Sec.map (K.d s t) (Fm μ α.1 β.1 U s p r y z) =
      ((n.negOnePow : ℤˣ) : ℤ) • bd (fun q y' => Fm μ α.1 β.1 U t q r y' z) p y +
      ((((-(p : ℤ) + n) + m).negOnePow : ℤˣ) : ℤ) • bd (fun q z' => Fm μ α.1 β.1 U t p q y z') r z := by
  by_cases h : (-(p : ℤ) + n) + (-(r : ℤ) + m) = s
  · have e : Fm μ α.1 β.1 U s p r y z = μ.mul U _ _ s h (ev α.1 p _ rfl U y) (ev β.1 r _ rfl U z) := by
      unfold Fm; rw [dif_pos h]
    rw [e, leib' μ U _ _ s (-(p : ℤ) + n + 1) (-(r : ℤ) + m + 1) t h rfl rfl hst,
      d_ev α p _ _ rfl rfl, d_ev β r _ _ rfl rfl, mul_zsmul_left, mul_zsmul_right, mul_bd_left, mul_bd_right,
      Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
    congr 2
    · refine bd_congr (fun q y' hq => ?_) y
      unfold Fm
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact mul_congr μ U α.1 β.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · refine bd_congr (fun q z' hq => ?_) z
      unfold Fm
      rw [dif_pos (by omega), dif_pos (by omega)]
      exact mul_congr μ U α.1 β.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · have e : Fm μ α.1 β.1 U s p r y z = 0 := by unfold Fm; rw [dif_neg h]
    have h0 := secmap_zsmul (K.d s t) (0 : ℤ) (0 : Sec (K.X s) U)
    rw [zero_smul, zero_smul] at h0
    rw [e, h0]
    rw [bd_congr (g := fun _ _ => (0 : Sec (K.X t) U)) (fun q y' hq => by unfold Fm; rw [dif_neg (by omega)]) y,
      bd_congr (g := fun _ _ => (0 : Sec (K.X t) U)) (fun q z' hq => by unfold Fm; rw [dif_neg (by omega)]) z,
      bd_zero', bd_zero', smul_zero, smul_zero, add_zero]
end LateralTheory.EtaleFoundations.EtaDelta
