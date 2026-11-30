-- Prove2me | solution 1 for GlobalTheory.isPotentialOn_contDiffAt_two_compatChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:32:14.170149+00:00
-- url     : https://prove2.me/submissions/5ba66da8-d19c-42db-94bf-edd643da9566

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_5d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothOnOpen
import Theorems.hex_f0.hex_9f.Thm_GlobalTheory_isPotentialOn_contDiffAt_top_compatChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X]
    (A : FinHolAtlas e X) (P : LocPot X) (O : Set X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (z : Fin e → ℂ) (hO : IsOpen O)
    (hP : IsPotentialOn A O P) (hψ : IsCompatChart A ψ)
    (hz : z ∈ ψ.target) (hzO : ψ.symm z ∈ O) :
    ContDiffAt ℝ 2 (P.φ (ψ.symm z) ∘ ψ.symm) z :=
  (isPotentialOn_contDiffAt_top_compatChart A P O ψ z hO hP hψ hz hzO).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by norm_cast)
end GlobalTheory
