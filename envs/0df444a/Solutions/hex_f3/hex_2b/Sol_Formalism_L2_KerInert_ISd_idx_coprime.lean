-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.idx_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:26.983506+00:00
-- url     : https://prove2.me/submissions/76f9c577-7fe7-4cc9-8afa-a3eea0f57da3

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} {D : D7} {N N' : ℕ}
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution [Fact p.Prime] {V : Type*} [AddCommGroup V] (La₁ La₂ : AddSubgroup V) (s : ℕ)
    (hs : Nat.Coprime s p) (hk : ∀ z ∈ La₂, s • z ∈ La₁) (h0 : (La₁.addSubgroupOf La₂).index ≠ 0) :
    Nat.Coprime (La₁.addSubgroupOf La₂).index p := by
  haveI : (La₁.addSubgroupOf La₂).FiniteIndex := ⟨h0⟩
  have hp : p.Prime := Fact.out
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  rw [AddSubgroup.index] at hdvd
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  induction g using QuotientAddGroup.induction_on with | H a => ?_
  have e : s • (a : La₂ ⧸ La₁.addSubgroupOf La₂) = 0 := by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.coe_nsmul]
    exact hk _ a.2
  have hd := addOrderOf_dvd_of_nsmul_eq_zero e
  rw [hg] at hd
  exact (Nat.Prime.coprime_iff_not_dvd hp).1 hs.symm hd
end Formalism.L2.KerInert.ISd
