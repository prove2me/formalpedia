-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.supersolvable_prime_index_above_normal_sylow
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T17:17:26.643455+00:00
-- url     : https://prove2.me/submissions/8f101289-195b-4002-b05d-603c93b179a0

import Definitions.hex_9a.hex_ed.Def_LocalConjugacy_Groups
import Definitions.hex_f8.hex_a3.Def_LocalConjugacy_Cohomology
import Definitions.hex_47.hex_bf.Def_LocalConjugacy_Examples
import Definitions.hex_64.hex_bc.Def_LocalConjugacy_Proof_Definitions
import Definitions.hex_49.hex_04.Def_LocalConjugacy_Proof_Bridges
import Definitions.hex_e2.hex_f6.Def_LocalConjugacy_Proof_Counterexamples_Heisenberg
import Definitions.hex_23.hex_a6.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergStructure
import Definitions.hex_e1.hex_0d.Def_LocalConjugacy_Proof_Counterexamples_HeisenbergSupersolvable
import Definitions.hex_15.hex_fc.Def_LocalConjugacy_Proof_ConcreteGroups
import Definitions.hex_e5.hex_cc.Def_LocalConjugacy_Targets
import Definitions.hex_bd.hex_e8.Def_LocalConjugacy_Proof_Compactness
import Definitions.hex_9b.hex_c3.Def_LocalConjugacy_Proof_ProfiniteSylow
import Definitions.hex_00.hex_4d.Def_LocalConjugacy_Proof_StructuralImages
import Definitions.hex_dd.hex_91.Def_LocalConjugacy_Proof_FiniteAbelianCohomology
import Definitions.hex_d4.hex_ca.Def_LocalConjugacy_Proof_AbelianComplement
import Definitions.hex_49.hex_2f.Def_LocalConjugacy_Proof_QuotientReduction
import Definitions.hex_f4.hex_48.Def_LocalConjugacy_Proof_Cohomology
import Definitions.hex_16.hex_76.Def_LocalConjugacy_Proof_InvariantRestriction
import Definitions.hex_5c.hex_d7.Def_LocalConjugacy_Proof_CocycleActions
import Definitions.hex_2e.hex_5c.Def_LocalConjugacy_Proof_CoprimeCohomology
import Definitions.hex_ed.hex_3a.Def_LocalConjugacy_Proof_CocycleDescent
import Definitions.hex_e1.hex_34.Def_LocalConjugacy_Proof_CocycleZorn
import Definitions.hex_7e.hex_49.Def_LocalConjugacy_Proof_CocycleProducts
import Definitions.hex_da.hex_c9.Def_LocalConjugacy_Proof_FiniteCoefficientSubgroup
import Definitions.hex_70.hex_36.Def_LocalConjugacy_Proof_CocycleInvarianceSubgroup
import Definitions.hex_c7.hex_14.Def_LocalConjugacy_Proof_CocycleInjectivity
import Definitions.hex_61.hex_1e.Def_LocalConjugacy_Proof_CocycleRebase
import Definitions.hex_b3.hex_f6.Def_LocalConjugacy_Proof_FiniteHall
import Definitions.hex_b4.hex_0a.Def_LocalConjugacy_Proof_SupersolvableStructure
import Definitions.hex_a7.hex_c6.Def_LocalConjugacy_Proof_ProfiniteHall
import Definitions.hex_b5.hex_4c.Def_LocalConjugacy_Proof_ActionProductTopology
import Definitions.hex_8f.hex_ae.Def_LocalConjugacy_Proof_HallCohomology
import Definitions.hex_62.hex_33.Def_LocalConjugacy_Proof_SupersolvableRestriction
import Definitions.hex_ed.hex_93.Def_LocalConjugacy_Proof_NilpotentCoefficients
import Definitions.hex_29.hex_19.Def_LocalConjugacy_Proof_NonabelianComplement
import Definitions.hex_3a.hex_b4.Def_LocalConjugacy_Proof_ComplementSupersolvable
import Definitions.hex_1f.hex_dc.Def_LocalConjugacy_Proof_Counterexamples_Quaternion
import Definitions.hex_a8.hex_de.Def_LocalConjugacy_Proof_QuaternionCohomology
import Definitions.hex_0a.hex_a4.Def_LocalConjugacy_Proof_QuaternionMatrices
import Definitions.hex_e9.hex_b2.Def_LocalConjugacy_Proof_QuaternionAction
import Definitions.hex_6e.hex_e8.Def_LocalConjugacy_Proof_QuaternionComplements
import Theorems.hex_a7.hex_a4.Thm_LocalConjugacy_Proof_LocalConjugacy_supersolvable_exists_prime_index

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy





universe u



private theorem supersolvable_prime_index_above_normal_sylow_preparedProof {G : Type*} [Group G] [Finite G]
    (hG : Supersolvable G) {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [P.toSubgroup.Normal] (hP : P.toSubgroup ≠ ⊤) :
    ∃ K : Subgroup G, K.Normal ∧ P.toSubgroup ≤ K ∧ K.index.Prime ∧ K.index ≠ p := by
  letI : Nontrivial (G ⧸ P.toSubgroup) := QuotientGroup.nontrivial_iff.mpr hP
  obtain ⟨D, hDn, hD⟩ := supersolvable_exists_prime_index
    (supersolvable_of_surjective hG (QuotientGroup.mk' P.toSubgroup)
      (QuotientGroup.mk'_surjective P.toSubgroup))
  letI := hDn
  let K := D.comap (QuotientGroup.mk' P.toSubgroup)
  have hPK : P.toSubgroup ≤ K := by
    simpa only [QuotientGroup.ker_mk'] using
      Subgroup.ker_le_comap (QuotientGroup.mk' P.toSubgroup) D
  have hKi : K.index = D.index := D.index_comap_of_surjective
    (QuotientGroup.mk'_surjective P.toSubgroup)
  refine ⟨K, inferInstance, hPK, hKi ▸ hD, fun he => ?_⟩
  have hd := Subgroup.index_dvd_of_le hPK
  rw [he] at hd
  exact P.not_dvd_index hd

section Profinite
variable {G : Type*} [Group G] [TopologicalSpace G] [Profinite G]









end Profinite
end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1

theorem solution :
∀ {G : Type u_1} [inst : Group.{u_1} G] [Finite.{u_1 + 1} G]
  (hG : @LocalConjugacy.Proof.LocalConjugacy.Supersolvable.{u_1} G inst) {p : Nat} [Fact (Nat.Prime p)]
  (P : @Sylow.{u_1} p G inst) [@Subgroup.Normal.{u_1} G inst (@Sylow.toSubgroup.{u_1} p G inst P)]
  (hP :
    @Ne.{u_1 + 1} (@Subgroup.{u_1} G inst) (@Sylow.toSubgroup.{u_1} p G inst P)
      (@Top.top.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instTop.{u_1} G inst))),
  @Exists.{u_1 + 1} (@Subgroup.{u_1} G inst) fun (K : @Subgroup.{u_1} G inst) =>
    And (@Subgroup.Normal.{u_1} G inst K)
      (And
        (@LE.le.{u_1} (@Subgroup.{u_1} G inst)
          (@Preorder.toLE.{u_1} (@Subgroup.{u_1} G inst)
            (@PartialOrder.toPreorder.{u_1} (@Subgroup.{u_1} G inst) (@Subgroup.instPartialOrder.{u_1} G inst)))
          (@Sylow.toSubgroup.{u_1} p G inst P) K)
        (And (Nat.Prime (@Subgroup.index.{u_1} G inst K)) (@Ne.{1} Nat (@Subgroup.index.{u_1} G inst K) p))) :=
  @LocalConjugacy.Proof.LocalConjugacy.supersolvable_prime_index_above_normal_sylow_preparedProof
