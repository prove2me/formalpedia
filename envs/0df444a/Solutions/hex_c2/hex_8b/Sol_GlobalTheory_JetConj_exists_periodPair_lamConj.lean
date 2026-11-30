-- Prove2me | solution 1 for GlobalTheory.JetConj.exists_periodPair_lamConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:21:10.77449+00:00
-- url     : https://prove2.me/submissions/678fc206-2da7-4ac5-a85a-109e07138a7a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_f5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SecondDerivSigmaProductAtZero
import Definitions.hex_42.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTaylorThetaTranslate
import Theorems.hex_8b.hex_1e.Thm_GlobalTheory_JetConj_mem_graph_iff_cj
import Theorems.hex_be.hex_8b.Thm_GlobalTheory_JetConj_isFieldGraph_graph
import Theorems.hex_2f.hex_33.Thm_GlobalTheory_JetConj_pair_mul
import Theorems.hex_3f.hex_bb.Thm_GlobalTheory_JetConj_pair_natCast
import Theorems.hex_ae.hex_1f.Thm_GlobalTheory_JetConj_pair_sub
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Filter Topology PeriodPair
open GlobalTheory GlobalTheory.JetConj
variable {Λ : AddSubgroup ℂ} {L : PeriodPair}
namespace GlobalTheory.JetConj
theorem _root_.solution (h : ∀ z, z ∈ Λ ↔ z ∈ L.lattice) {M : IntermediateField ℚ ℂ}
    (ρ : M →ₐ[ℚ] ℂ) (h2 : g2 Λ ∈ M) (h3 : g3 Λ ∈ M) :
    ∃ L' : PeriodPair, (∀ z, z ∈ lamConj M ρ Λ ↔ z ∈ L'.lattice) ∧ (L.g₂, L'.g₂) ∈ graph M ρ := by
  obtain ⟨a2, a3, hd, -, -, -, hex⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L Λ h
  have m2 : (g2 Λ, cj M ρ (g2 Λ)) ∈ graph M ρ := mem_graph_iff_cj.2 ⟨h2, rfl⟩
  have m3 : (g3 Λ, cj M ρ (g3 Λ)) ∈ graph M ρ := mem_graph_iff_cj.2 ⟨h3, rfl⟩
  have md := pair_sub (pair_mul m2 (pair_mul m2 m2))
    (pair_mul (pair_natCast _ 27) (pair_mul m3 m3))
  obtain ⟨L', b2, b3⟩ := hex (cj M ρ (g2 Λ)) (cj M ρ (g3 Λ)) (by
    intro e
    apply hd
    have := ((isFieldGraph_graph M ρ).1 _ _ md).2 (by push_cast; linear_combination e)
    unfold TaylorLogMetric.discr
    push_cast at this
    linear_combination this)
  obtain ⟨c2, c3, -, -, -, huniq, -⟩ :=
    GlobalTheory.LatticeInvariants.invariants_dictionary L' L'.lattice.toAddSubgroup (fun _ => Iff.rfl)
  have hs := Classical.epsilon_spec (p := fun Λ' : AddSubgroup ℂ =>
    g2 Λ' = ρ (TaylorLogMetric.liftM M (g2 Λ)) ∧ g3 Λ' = ρ (TaylorLogMetric.liftM M (g3 Λ)))
    ⟨L'.lattice.toAddSubgroup, c2.trans b2, c3.trans b3⟩
  have e : lamConj M ρ Λ = L'.lattice.toAddSubgroup :=
    huniq _ (hs.1.trans (c2.trans b2).symm) (hs.2.trans (c3.trans b3).symm)
  refine ⟨L', fun z => by rw [e]; rfl, ?_⟩
  rw [← a2, b2]
  exact m2
end GlobalTheory.JetConj
