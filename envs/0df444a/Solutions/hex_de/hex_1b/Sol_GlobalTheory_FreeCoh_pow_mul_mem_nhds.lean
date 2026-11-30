-- Prove2me | solution 1 for GlobalTheory.FreeCoh.pow_mul_mem_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:13:15.939297+00:00
-- url     : https://prove2.me/submissions/4e26eb5e-1046-465b-b8bb-644da0aa412e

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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a2.hex_20.Thm_GlobalTheory_CoefInt_integers_laws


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
namespace GlobalTheory.FreeCoh
theorem _root_.solution {l : ℕ} [Fact l.Prime] (LL : FinExt l) (lam : ↥(OL LL)) (hi : Irreducible lam)
    (U : Set ↥LL.1) (hU : U ∈ 𝓝 (0 : ↥LL.1)) : ∃ a : ℕ, ∀ x : ↥(OL LL), algebraMap ↥(OL LL) ↥LL.1 (lam ^ a * x) ∈ U := by
  obtain ⟨_, -, hA, -⟩ := GlobalTheory.CoefInt.integers_laws l LL
  have hc : Continuous (algebraMap ↥(OL LL) ↥LL.1) := continuous_subtype_val
  obtain ⟨a, ha⟩ := (isAdic_iff.mp hA).2 _ (hc.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact hU))
  refine ⟨a, fun x => ha (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ a))⟩
  exact hi.not_isUnit
end GlobalTheory.FreeCoh
