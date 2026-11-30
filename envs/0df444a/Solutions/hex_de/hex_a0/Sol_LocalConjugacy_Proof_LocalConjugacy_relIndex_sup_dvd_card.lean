-- Prove2me | solution 1 for LocalConjugacy.Proof.LocalConjugacy.relIndex_sup_dvd_card
-- status  : ACCEPTED   (prove)
-- author  : @burkh4rt
-- created : 2026-09-30T17:23:00.317117+00:00
-- url     : https://prove2.me/submissions/ec26626c-52f6-4614-8fe2-aa8c94d8b426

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
import Theorems.hex_9a.hex_ca.Thm_LocalConjugacy_Proof_LocalConjugacy_index_eq_relIndex_of_supplements

/-! Kernel-checked proof and its local helpers, retaining their original scopes. -/

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy

section Algebra
variable {G F : Type*} [Group G] [Group F]

















end Algebra

section Topology
variable {G F : Type*} [Group G] [Group F]
  [TopologicalSpace G] [Profinite G] [TopologicalSpace F] [Finite F] [DiscreteTopology F]





end Topology

section Finite
variable {G : Type*} [Group G] [Finite G]



private theorem index_dvd_card_of_supplements (N H : Subgroup G) [N.Normal]
    (hs : Supplements N H) : H.index ∣ Nat.card N := by
  rw [index_eq_relIndex_of_supplements N H hs]
  exact H.relIndex_dvd_card N



end Finite
end LocalConjugacy

end LocalConjugacy.Proof

end

section




namespace LocalConjugacy.Proof

namespace LocalConjugacy
open scoped Pointwise

section Algebra
variable {G F : Type*} [Group G] [Group F]













end Algebra

section Finite
variable {G : Type*} [Group G] [Finite G]



private theorem relIndex_sup_dvd_card_preparedProof (A H : Subgroup G) [A.Normal] :
    H.relIndex (A ⊔ H) ∣ Nat.card A := by
  let L := A ⊔ H
  have hs : Supplements (A.subgroupOf L) (H.subgroupOf L) := by
    intro x
    have hm : (x : G) ∈ (A : Set G) * (H : Set G) := by
      rw [← Subgroup.normal_mul]
      exact x.property
    obtain ⟨a, ha, h, hh, he⟩ := hm
    exact ⟨⟨a, (show A ≤ L from le_sup_left) ha⟩, ha,
      ⟨h, (show H ≤ L from le_sup_right) hh⟩, hh, Subtype.ext he⟩
  have hd := index_dvd_card_of_supplements (A.subgroupOf L) (H.subgroupOf L) hs
  have hc : Nat.card (A.subgroupOf L) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show A ≤ L from le_sup_left)).toEquiv
  rwa [hc] at hd











end Finite
end LocalConjugacy

end LocalConjugacy.Proof

end

universe u_1

theorem solution :
∀ {G : Type u_1} [inst : Group.{u_1} G] [Finite.{u_1 + 1} G] (A H : @Subgroup.{u_1} G inst)
  [@Subgroup.Normal.{u_1} G inst A],
  @Dvd.dvd.{0} Nat Nat.instDvd
    (@Subgroup.relIndex.{u_1} G inst H
      (@Max.max.{u_1} (@Subgroup.{u_1} G inst)
        (@SemilatticeSup.toMax.{u_1} (@Subgroup.{u_1} G inst)
          (@Lattice.toSemilatticeSup.{u_1} (@Subgroup.{u_1} G inst)
            (@ConditionallyCompleteLattice.toLattice.{u_1} (@Subgroup.{u_1} G inst)
              (@CompleteLattice.toConditionallyCompleteLattice.{u_1} (@Subgroup.{u_1} G inst)
                (@Subgroup.instCompleteLattice.{u_1} G inst)))))
        A H))
    (Nat.card.{u_1}
      (@Subtype.{u_1 + 1} G fun (x : G) =>
        @Membership.mem.{u_1, u_1} G (@Subgroup.{u_1} G inst)
          (@SetLike.instMembership.{u_1, u_1} (@Subgroup.{u_1} G inst) G (@Subgroup.instSetLike.{u_1} G inst)) A x)) :=
  @LocalConjugacy.Proof.LocalConjugacy.relIndex_sup_dvd_card_preparedProof
