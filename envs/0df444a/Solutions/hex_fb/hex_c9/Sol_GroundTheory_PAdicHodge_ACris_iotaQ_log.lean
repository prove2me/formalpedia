-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.iotaQ_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:53.265203+00:00
-- url     : https://prove2.me/submissions/58cdbc19-39c3-44d8-bd3e-040c6f1b5c2e

import Mathlib
import Definitions.hex_cc.hex_01.Def_GroundTheory_PAdicHodge_ACrisBdRInj
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Theorems.hex_5c.hex_2e.Thm_GroundTheory_PAdicHodge_ACris_iotaM_of
import Theorems.hex_84.hex_68.Thm_GroundTheory_PAdicHodge_ACris_mk_dpow_eq_zero
import Theorems.hex_31.hex_41.Thm_GroundTheory_PAdicHodge_ACris_coe_dpowZero
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_log
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique
import Theorems.hex_28.hex_c9.Thm_GroundTheory_PAdicHodge_isAdicSum_of_eq_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector IsLocalRing
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p] [CharZero K]
set_option maxHeartbeats 2000000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : AInf K p} (hx : x ∈ RingHom.ker (fontaineTheta (normInteger K) p)) (m : ℕ) :
    iotaQ K p m (log hx) = Ideal.Quotient.mk (kerAway K p ^ m)
      (∑ n ∈ Finset.range m, (logTermZero hx n : Localization.Away (p : AInf K p))) := by
  have hle : Ideal.span {(p : ACris K p)} ≤
      (Ideal.span {(p : acrisQ K p m)}).comap (embedding₂ K p m) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  have hsum := (isAdicSum_log hx).map (embedding₂ K p m) hle
  have hterm : ∀ n, ((embedding₂ K p m (logTerm hx n) : acrisQ K p m) :
      Localization.Away (p : AInf K p) ⧸ kerAway K p ^ m) =
      Ideal.Quotient.mk (kerAway K p ^ m) (logTermZero hx n : Localization.Away (p : AInf K p)) :=
    fun n => by
      rw [logTerm, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        iotaM_of]
      rfl
  have hzero : ∀ n, m ≤ n → embedding₂ K p m (logTerm hx n) = 0 := fun n hn => by
    apply Subtype.ext
    rw [hterm, ZeroMemClass.coe_zero, logTermZero]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one,
      SubringClass.coe_natCast, coe_dpowZero, map_mul, mk_dpow_eq_zero hx (Nat.le_succ_of_le hn),
      mul_zero]
  have h0 := isAdicSum_of_eq_zero (I := Ideal.span {(p : acrisQ K p m)}) hzero
  have h := hsum.unique h0
  rw [iotaQ, RingHom.comp_apply, h, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => hterm n
end GroundTheory.PAdicHodge.ACris
