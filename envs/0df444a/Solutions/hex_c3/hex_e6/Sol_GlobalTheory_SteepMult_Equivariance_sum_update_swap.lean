-- Prove2me | solution 1 for GlobalTheory.SteepMult.Equivariance.sum_update_swap
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:07:35.999233+00:00
-- url     : https://prove2.me/submissions/0655d93e-87f1-4b81-8cd5-04d9ced77830

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_93.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationMapEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Equivariance
variable {R S : ℕ}
theorem solution {ι B : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid B] {k : ℕ} (i : Fin k)
    (F : (Fin k → ι) → (Fin k → ι) → ι → ι → B) :
    ∑ g, ∑ x, F g (Function.update g i x) (g i) x = ∑ g, ∑ y, F (Function.update g i y) g y (g i) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Finset.sum_nbij' (fun p => (Function.update p.1 i p.2, p.1 i))
    (fun p => (Function.update p.1 i p.2, p.1 i)) ?_ ?_ ?_ ?_ ?_ <;> simp
