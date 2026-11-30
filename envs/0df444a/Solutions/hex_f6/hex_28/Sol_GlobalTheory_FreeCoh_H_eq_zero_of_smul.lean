-- Prove2me | solution 1 for GlobalTheory.FreeCoh.H_eq_zero_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:24:39.984077+00:00
-- url     : https://prove2.me/submissions/5672b140-aba1-4da1-ae24-af2eecf65138

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_78.hex_31.Thm_GlobalTheory_FreeCoh_tmul_one_eq_zero
import Theorems.hex_3a.hex_da.Thm_GlobalTheory_FreeCoh_ev_cobZ
import Theorems.hex_be.hex_74.Thm_GlobalTheory_FreeCoh_mk_cobZ
import Theorems.hex_62.hex_59.Thm_GlobalTheory_FreeCoh_eq_zero_of_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
variable {G LL O V : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  (L : Lattice (O := O) ρ) (χ : G →* Oˣ) (lam : O)
variable {L lam}
namespace GlobalTheory.FreeCoh
theorem _root_.solution (hc : ∀ v, Continuous fun g => twistRep ρ (chiLL LL χ⁻¹) g v)
    (hl : algebraMap O LL lam ≠ 0) (h0 : (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})).invariants = ⊥)
    (h : H1tw L χ) (hh : lam • h = 0) : h = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ h
  rw [← Submodule.Quotient.mk_smul] at hh
  obtain ⟨t, ht, e⟩ := (Submodule.Quotient.mk_eq_zero _).mp hh
  have e' : cobZ χ hc ⟨t, ht⟩ = lam • c := Subtype.ext e
  have h1 : (⟨t, ht⟩ : ↥L.T) ⊗ₜ[O] (1 : O ⧸ Ideal.span {lam}) = 0 := by
    refine (Submodule.eq_bot_iff _).mp h0 _ fun g => ?_
    rw [coefRep_tmul, ← sub_eq_zero, ← TensorProduct.sub_tmul, tmul_one_eq_zero, ← ev_cobZ χ hc, e', map_smul]
    exact ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := (tmul_one_eq_zero _).mp h1
  have e2 : c = cobZ χ hc y := by
    refine Subtype.ext (funext fun g => ?_)
    have h3 : lam • ((evT (twLattice L χ⁻¹) g c : ↥L.T) - evT (twLattice L χ⁻¹) g (cobZ χ hc y)) = 0 := by
      rw [smul_sub, ← map_smul, ← e', ev_cobZ, ev_cobZ, hy, map_smul, smul_sub, sub_self]
    exact congrArg Subtype.val (sub_eq_zero.mp (eq_zero_of_smul hl _ h3))
  rw [e2, mk_cobZ]
end GlobalTheory.FreeCoh
