-- Prove2me | solution 1 for GlobalTheory.TopSteps.FinSummandDim.sum_card_neg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:56:33.342217+00:00
-- url     : https://prove2.me/submissions/9f4f3fd0-ba8f-42af-aeb2-1bf45ac1d19b

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_eb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStableLatticeModIrreducibleEqBot
import Definitions.hex_a2.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveMaxUnramifiedSubfieldAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummandDim
open Module TensorProduct
open GlobalTheory.AdmLoc GlobalTheory.TopSteps GlobalTheory.TopSteps.FinSummand Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (S : TopSit P)
theorem solution :
    ∑ i, Multiset.card (((S.D.U i).map (· + -S.D.w i)).filter (· < 0)) = S.D.dsum := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.filter_map, Multiset.card_map, TopData.d]
  exact congrArg _ (Multiset.filter_congr fun u _ => by simp)
