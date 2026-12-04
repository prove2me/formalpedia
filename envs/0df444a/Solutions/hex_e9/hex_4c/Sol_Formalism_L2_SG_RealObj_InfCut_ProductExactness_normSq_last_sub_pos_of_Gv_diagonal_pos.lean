-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.normSq_last_sub_pos_of_Gv_diagonal_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:43:26.305448+00:00
-- url     : https://prove2.me/submissions/afa62166-09dd-4d2f-8df3-a7f1ef569d08

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_dc.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObjInhab
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Theorems.hex_bd.hex_17.Thm_Formalism_L2_SG_RealObj_Dl_diagonal
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution {r : ℕ} (T T' : ℝ) (c : Fin (r + 1) → ℂ) (hG : 0 < Gv T T' (Matrix.diagonal c)) :
    0 < ‖c (Fin.last r)‖ ^ 2 - T * T' := by
  have h1 := Dl_diagonal c (r + 1) le_rfl
  have h2 := Dl_diagonal c r (Nat.le_succ r)
  rw [Fin.prod_univ_castSucc] at h1
  set P := ∏ i : Fin r, c (Fin.castSucc i)
  have e1 : (∏ i : Fin r, c (Fin.castLE le_rfl (Fin.castSucc i))) = P :=
    Finset.prod_congr rfl fun i _ => by congr 1
  have e2 : (∏ i : Fin r, c (Fin.castLE (Nat.le_succ r) i)) = P :=
    Finset.prod_congr rfl fun i _ => by congr 1
  have e3 : Fin.castLE (le_refl (r + 1)) (Fin.last r) = Fin.last r := Fin.ext rfl
  rw [e1, e3] at h1
  rw [e2] at h2
  unfold Gv at hG
  rw [h1, h2, norm_mul, mul_pow] at hG
  by_contra hn
  push Not at hn
  have hP : 0 ≤ ‖P‖ ^ 2 := sq_nonneg _
  nlinarith
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
