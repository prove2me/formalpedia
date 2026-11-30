-- Prove2me | solution 1 for GlobalTheory.ThetaConj.exists_periodPair_lamConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:29:13.697178+00:00
-- url     : https://prove2.me/submissions/fb95e6d8-d4aa-410b-851b-fe60edde3cbc

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianPairingRationalValues
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatible
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary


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
open GlobalTheory GlobalTheory.ThetaConj
open MeasureTheory
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaConj
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ)
    (M : IntermediateField ℚ ℂ) (ρ : M →ₐ[ℚ] ℂ) (h2 : g2 (lamOf D cc δ) ∈ M)
    (h3 : g3 (lamOf D cc δ) ∈ M) :
    ∃ P : PeriodPair, (∀ z, z ∈ lamConj M ρ (lamOf D cc δ) ↔ z ∈ P.lattice) ∧
      g2 (lamConj M ρ (lamOf D cc δ)) = ρ (liftM M (g2 (lamOf D cc δ))) ∧
      g3 (lamConj M ρ (lamOf D cc δ)) = ρ (liftM M (g3 (lamOf D cc δ))) := by
  obtain ⟨⟨w₁, w₂, hw, -⟩, -, hΔ, -⟩ :=
    GlobalTheory.CurveLattice.lattice_of_curve D (GlobalTheory.InducedType.induced_type D).1 cc δ hc
  have hne : ρ (liftM M (g2 (lamOf D cc δ))) ^ 3 - 27 * ρ (liftM M (g3 (lamOf D cc δ))) ^ 2 ≠ 0 := by
    have : liftM M (g2 (lamOf D cc δ)) ^ 3 - 27 * liftM M (g3 (lamOf D cc δ)) ^ 2 = 1 := by
      apply Subtype.ext
      unfold TaylorLogMetric.liftM
      rw [dif_pos h2, dif_pos h3]
      exact hΔ
    have h := congrArg ρ this
    rw [map_sub, map_mul, map_pow, map_pow, map_ofNat, map_one] at h
    rw [h]
    exact one_ne_zero
  let P₀ : PeriodPair := ⟨w₁, w₂, hw⟩
  obtain ⟨P, hP2, hP3⟩ :=
    (GlobalTheory.LatticeInvariants.invariants_dictionary P₀ P₀.lattice.toAddSubgroup fun _ => Iff.rfl).2.2.2.2.2.2 _ _ hne
  obtain ⟨e2, e3, -, -, -, hu, -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary P P.lattice.toAddSubgroup fun _ => Iff.rfl
  have hs := Classical.epsilon_spec (p := fun Λ' : AddSubgroup ℂ =>
    g2 Λ' = ρ (liftM M (g2 (lamOf D cc δ))) ∧ g3 Λ' = ρ (liftM M (g3 (lamOf D cc δ))))
    ⟨_, e2.trans hP2, e3.trans hP3⟩
  refine ⟨P, fun z => ?_, hs⟩
  have : lamConj M ρ (lamOf D cc δ) = P.lattice.toAddSubgroup :=
    hu _ (hs.1.trans (e2.trans hP2).symm) (hs.2.trans (e3.trans hP3).symm)
  rw [this]
  rfl
end GlobalTheory.ThetaConj
