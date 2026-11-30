-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.projector_factor_lowering_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:06:02.166241+00:00
-- url     : https://prove2.me/submissions/5c9e6af6-f40b-437c-be5c-9b32f14cb987

import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
import Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
import Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
import Theorems.hex_d0.hex_2d.Thm_Formalism_MainNotions_G_ExtremalProjector_raising_lowering_mul_comm_add
import Theorems.hex_b8.hex_44.Thm_Formalism_MainNotions_G_ExtremalProjector_cartan_raising_commute
import Theorems.hex_18.hex_88.Thm_Formalism_MainNotions_G_ExtremalProjector_cartan_difference_apply_weight
import Theorems.hex_0c.hex_78.Thm_Formalism_MainNotions_G_ExtremalProjector_pf_eq_P
import Theorems.hex_27.hex_fc.Thm_Formalism_MainNotions_G_ExtremalProjector_sl2_projector_apply_f_eq_smul_f_projector_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {E : GLOps n K V} (hE : IsGLRep E) {a b : Fin n} (hab : a ≠ b) (ν : Fin n → ℤ) (s T : ℕ)
    (hnil : (E a b) ^ T = 0) (z : V) (hz : z ∈ weightSp E ν) :
    pf E a b s T (E b a z) =
      (((s : K) + 1 - ((ν a : K) - (ν b : K))) / ((s : K) + 1)) • E b a (pf E a b (s + 1) T z) := by
  rw [pf_eq_P, pf_eq_P]
  exact sl2_projector_apply_f_eq_smul_f_projector_succ (raising_lowering_mul_comm_add hE a b) (cartan_raising_commute hE hab) (cartan_difference_apply_weight E a b ν z hz) s T hnil
end Formalism.MainNotions.G.ExtremalProjector
