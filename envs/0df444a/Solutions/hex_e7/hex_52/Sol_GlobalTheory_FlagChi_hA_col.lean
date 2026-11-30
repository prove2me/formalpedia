-- Prove2me | solution 1 for GlobalTheory.FlagChi.hA_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:08:03.48744+00:00
-- url     : https://prove2.me/submissions/760ce8e5-44d8-4ee3-9c5d-f664a257e1d8

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_5a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumMod
import Theorems.hex_38.hex_f2.Thm_GlobalTheory_FlagChi_mul_matIn
import Theorems.hex_37.hex_a0.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagChi
open Formalism.L2.SG.Pf.unitaryCongruence
namespace GlobalTheory.FlagChi
theorem _root_.solution (I : AutInst) (β : GL (Fin I.n) (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)) (x : I.Gf) (p q : Fin I.n) :
    hA I (colOf I β p) (I.fmat x *ᵥ colOf I β q) = ∑ l, matIn I β x l q * gramIn I β p l := by
  have e : I.fmat x *ᵥ colOf I β q = ∑ l, matIn I β x l q • colOf I β l := by
    funext i
    have := congrFun (congrFun (mul_matIn I β x) i) q
    rw [Finset.sum_apply]
    refine Eq.trans this.symm ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [e, ← hL_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hL_apply, hA_smul_right]
  rfl
end GlobalTheory.FlagChi
