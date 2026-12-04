-- Prove2me | solution 1 for GlobalTheory.SmoothCyclic.dRep_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:37:13.280269+00:00
-- url     : https://prove2.me/submissions/a6a877bf-ae6c-4eec-8d66-383ff8ace97e

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Theorems.hex_1e.hex_38.Thm_GlobalTheory_SmoothCyclic_conj_lie
import Theorems.hex_4c.hex_f1.Thm_GlobalTheory_SmoothCyclic_exp_conj_of_mul
import Theorems.hex_30.hex_f2.Thm_GlobalTheory_SmoothCyclic_exp_memJ
import Theorems.hex_58.hex_dd.Thm_GlobalTheory_SmoothCyclic_rep_mul
import Theorems.hex_66.hex_15.Thm_GlobalTheory_SmoothCyclic_hasDerivAt_dRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.SmoothCyclic
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.SmoothCyclic
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) {w : H} (hw : w ∈ smSub ε σ) {g A X : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) (hA : A * g = 1) (hX : X ∈ lieJ ε) : dRep σ X (σ g w) = σ g (dRep σ (A * X * g) w) := by
  have hm : A * X * g ∈ lieJ ε := conj_lie hA hg hX
  have h := ((σ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_dRep hw hm)
  refine HasDerivAt.deriv (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  show σ _ (σ g w) = σ g (σ _ w)
  rw [rep_mul hσ (exp_memJ hX t) hg, rep_mul hσ hg (exp_memJ hm t), exp_conj_of_mul hA,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_eq_one_comm.1 hA, Matrix.one_mul]
end GlobalTheory.SmoothCyclic
