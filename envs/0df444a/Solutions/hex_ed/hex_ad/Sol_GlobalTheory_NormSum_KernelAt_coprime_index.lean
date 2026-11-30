-- Prove2me | solution 1 for GlobalTheory.NormSum.KernelAt.coprime_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:05:38.407884+00:00
-- url     : https://prove2.me/submissions/e93a5a01-bd35-48fe-85af-337751f3014a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt
namespace GlobalTheory.NormSum.KernelAt
theorem _root_.solution {V : Type*} [AddCommGroup V] (A₀ A₁ : AddSubgroup V) (hfg : A₁.FG) (s p : ℕ)
    (hp : p.Prime) (hs : Nat.Coprime s p) (h : ∀ x ∈ A₁, s • x ∈ A₀) :
    Nat.Coprime (A₀.addSubgroupOf A₁).index p := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hs
    exact hp.one_lt.ne' hs
  haveI : AddGroup.FG A₁ := (AddGroup.fg_iff_addSubgroup_fg A₁).2 hfg
  have hk : ∀ q : A₁ ⧸ A₀.addSubgroupOf A₁, s • q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
      exact h x x.2
  haveI : Finite (A₁ ⧸ A₀.addSubgroupOf A₁) := by
    apply AddCommGroup.finite_of_fg_torsion
    intro q
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨s, Nat.pos_of_ne_zero hs0, hk q⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := A₁ ⧸ A₀.addSubgroupOf A₁) p hd
  have : p ∣ s := hq ▸ addOrderOf_dvd_of_nsmul_eq_zero (hk q)
  exact (Nat.Prime.coprime_iff_not_dvd hp).1 hs.symm this
end GlobalTheory.NormSum.KernelAt
