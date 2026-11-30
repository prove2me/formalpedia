-- Prove2me | solution 1 for GlobalTheory.TopVanish.exists_residue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:43.453133+00:00
-- url     : https://prove2.me/submissions/78ab2f93-833a-4372-b313-b6f5ae5ed93b

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish
namespace GlobalTheory.TopVanish
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {lam : O}
    (hlam : Irreducible lam) (l : ℕ) [Fact l.Prime] (hl : ¬ IsUnit (l : O))
    (hf : Finite (O ⧸ Ideal.span {(l : O) ^ 1})) :
    ∃ (k : Type) (_ : Field k) (_ : Algebra O k) (_ : CharP k l) (_ : Finite k),
      Function.Surjective (algebraMap O k) ∧ ∀ x, algebraMap O k x = 0 ↔ lam ∣ x := by
  have h0 : algebraMap O (IsLocalRing.ResidueField O) l = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hl
  refine ⟨IsLocalRing.ResidueField O, inferInstance, inferInstance,
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rwa [map_natCast] at h0), ?_,
    IsLocalRing.residue_surjective, fun x => ?_⟩
  · refine Finite.of_surjective (Ideal.Quotient.factor (S := Ideal.span {(l : O) ^ 1})
      (T := IsLocalRing.maximalIdeal O) ?_) (Ideal.Quotient.factor_surjective _)
    rw [pow_one, Ideal.span_singleton_le_iff_mem]
    exact hl
  · rw [← Ideal.mem_span_singleton, ← hlam.maximalIdeal_eq]
    exact IsLocalRing.residue_eq_zero_iff _
end GlobalTheory.TopVanish
