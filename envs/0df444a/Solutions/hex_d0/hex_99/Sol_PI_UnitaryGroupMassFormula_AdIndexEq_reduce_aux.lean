-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AdIndexEq.reduce_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:07:02.0814+00:00
-- url     : https://prove2.me/submissions/8042629a-2457-4a34-b813-d82203f850c3

import Definitions.hex_e4.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_LiftMatMapSame
import Definitions.hex_a2.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionB
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_f6.hex_67.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicIndexEquality_Reduce
import Theorems.hex_44.hex_5f.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_matV_inv_mul
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_62.hex_8d.Thm_P2M_PI_UnitaryGroupMassFormula_AdIndexEq_lift_unitary__aeacbbc760c2
import Theorems.hex_aa.hex_ea.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_compact_local_global
import Theorems.hex_02.hex_bd.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_matrix_v_unitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AdIndexEq
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped TensorProduct
open Formalism.MainNotions.S
namespace PI.UnitaryGroupMassFormula.AdIndexEq
theorem _root_.solution (I : AutInst) (S : Finset (HeightOneSpectrum (𝓞 I.F))) :
    ∀ x : I.Gf, (∀ v, v ∉ S → matV I v (x : GL (Fin I.n) (I.E ⊗[I.F] Af I.F)) ∈ Kv I v) →
      x ∈ Subgroup.closure ({y | ∃ v, SuppAt I v y} ∪ (PI.AdIndexEq.Ksub I : Set I.Gf)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro x hx
    apply Subgroup.subset_closure
    right
    exact (compact_local_global I x).2 (fun v => hx v (by simp))
  | insert a S ha ih =>
    intro x hx
    obtain ⟨y, hy, hsupp⟩ := lift_unitary' I a _ (matrix_v_unitary I a x)
    have hx' := ih (y⁻¹ * x) (fun v hv => by
      rw [matV_inv_mul]
      by_cases hva : v = a
      · subst hva
        rw [hy, inv_mul_cancel]
        exact one_mem _
      · rw [hsupp v hva, inv_one, one_mul]
        exact hx v (by simp [hva, hv]))
    have hyc : y ∈ Subgroup.closure ({y | ∃ v, SuppAt I v y} ∪ (PI.AdIndexEq.Ksub I : Set I.Gf)) :=
      Subgroup.subset_closure (Or.inl ⟨a, hsupp⟩)
    have := mul_mem hyc hx'
    rwa [mul_inv_cancel_left] at this
end PI.UnitaryGroupMassFormula.AdIndexEq
