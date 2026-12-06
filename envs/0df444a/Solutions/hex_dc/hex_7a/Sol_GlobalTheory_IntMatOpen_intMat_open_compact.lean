-- Prove2me | solution 1 for GlobalTheory.IntMatOpen.intMat_open_compact
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:15.040367+00:00
-- url     : https://prove2.me/submissions/8bf50dee-54da-45f9-b8de-3ded4fe84db8

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_03.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_AdeleLC
import Definitions.hex_55.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactIntegralMatrixAddSubgroup
import Theorems.hex_df.hex_aa.Thm_GlobalTheory_IntMatOpen_coe_intLat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.IntMatOpen
open IsDedekindDomain.HeightOneSpectrum
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (a b : ℕ), ∃ Λ : AddSubgroup (Matrix (Fin a) (Fin b) (w.adicCompletion E)), IsOpen (Λ : Set (Matrix (Fin a) (Fin b) (w.adicCompletion E))) ∧ IsCompact (Λ : Set (Matrix (Fin a) (Fin b) (w.adicCompletion E))) ∧ intMat a b w = AddSubgroup.toSubgroup Λ := by
  intro E _ _ w a b
  refine ⟨intLat E w a b, ?_, ?_, ?_⟩
  · rw [coe_intLat]
    exact isOpen_set_pi Set.finite_univ fun i _ => isOpen_set_pi Set.finite_univ fun j _ =>
      Valued.isOpen_valuationSubring _
  · rw [coe_intLat]
    exact isCompact_univ_pi fun i => isCompact_univ_pi fun j =>
      PI.AdicCompletionValuation.isCompact_adicCompletionIntegers E w
  · have hS : {X : Multiplicative (Matrix (Fin a) (Fin b) (w.adicCompletion E)) |
        ∀ i j, Valued.v (Multiplicative.toAdd X i j) ≤ 1} =
        ((AddSubgroup.toSubgroup (intLat E w a b) : Subgroup _) : Set _) := by
      ext X; rfl
    unfold intMat
    rw [hS, Subgroup.closure_eq]
